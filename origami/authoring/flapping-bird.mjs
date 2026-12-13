#!/usr/bin/env node
/* Authoring script for the Flapping Bird model.

   Computes the crease pattern and every fold state with exact geometry, then
   writes the model data into ../index.html between the
   "BEGIN GENERATED MODEL: flappingBird" / "END GENERATED MODEL" markers.

   Run:  node origami/authoring/flapping-bird.mjs
   The HTML tool itself needs no build step; this script is only how the data
   was produced. Vertex indices in the output come from the labels below.

   Model space: sheet on the table in the XY plane, -1..1, x right, y away from
   the viewer, z up. Front (colored) side = +z face normal when flat. */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const HTML = path.join(HERE, '..', 'index.html');
const R2 = Math.SQRT2, DEG = Math.PI / 180, EPS = 1e-9;

/* ---------------- vector helpers ---------------- */
const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const len = a => Math.hypot(a[0], a[1], a[2]);
const norm = a => mul(a, 1 / len(a));
function rotate(p, A, k, ang) { // Rodrigues, k unit
  const v = sub(p, A), c = Math.cos(ang), s = Math.sin(ang);
  const r = add(add(mul(v, c), mul(cross(k, v), s)), mul(k, dot(k, v) * (1 - c)));
  return add(r, A);
}

/* ---------------- crease pattern ---------------- */
const KD = 2 - R2;          // |O K| : K on each half-midline, where the kite creases land
const XD = 1 - 1 / R2;      // X on each half-diagonal (inner-square side midpoint), |O X| = sqrt2 - 1
const labels = [], coords = [], V = {};
const addV = (l, p) => { V[l] = coords.length; labels.push(l); coords.push(p); };
const CORNER = { BL: [-1, -1], BR: [1, -1], TR: [1, 1], TL: [-1, 1] };
const MID = { B: [0, -1], R: [1, 0], T: [0, 1], L: [-1, 0] };
addV('O', [0, 0]);
for (const c in CORNER) addV('C_' + c, CORNER[c]);
for (const d in MID) addV('E_' + d, MID[d]);
for (const d in MID) addV('K_' + d, [MID[d][0] * KD, MID[d][1] * KD]);
for (const c in CORNER) addV('X_' + c, [CORNER[c][0] * XD, CORNER[c][1] * XD]);

// Octant = triangle (O, E_d, C_c); each split into 3 rigid triangles by the
// inner-square side K_d-X_c and the kite crease C_c-K_d.
const OCTANTS = [['B', 'BL'], ['L', 'BL'], ['L', 'TL'], ['T', 'TL'], ['T', 'TR'], ['R', 'TR'], ['R', 'BR'], ['B', 'BR']];
const faces = [], faceOctant = [];
const area2 = f => { let a = 0; for (let i = 0; i < f.length; i++) { const p = coords[f[i]], q = coords[f[(i + 1) % f.length]]; a += p[0] * q[1] - q[0] * p[1]; } return a; };
const addF = (f, oct) => { if (area2(f) < 0) f.reverse(); faces.push(f); faceOctant.push(oct); };
OCTANTS.forEach(([d, c], oi) => {
  const O = V.O, K = V['K_' + d], X = V['X_' + c], C = V['C_' + c], E = V['E_' + d];
  addF([O, K, X], oi); addF([K, C, X], oi); addF([K, E, C], oi);
});
const nV = coords.length, nF = faces.length;

const ekey = (a, b) => (a < b ? a + ',' + b : b + ',' + a);
const edgeMap = new Map(), edges = [], edgeFaces = [];
faces.forEach((f, fi) => f.forEach((a, j) => {
  const b = f[(j + 1) % f.length], k = ekey(a, b);
  if (!edgeMap.has(k)) { edgeMap.set(k, edges.length); edges.push([Math.min(a, b), Math.max(a, b)]); edgeFaces.push([]); }
  edgeFaces[edgeMap.get(k)].push(fi);
}));
const edgeOf = (la, lb) => edgeMap.get(ekey(V[la], V[lb]));

/* ---------------- state helpers ---------------- */
const flat = coords.map(p => [p[0], p[1], 0]);
const clone = S => S.map(p => p.slice());
const faceNormal = (S, f) => { const [a, b, c] = faces[f].map(v => S[v]); return norm(cross(sub(b, a), sub(c, a))); };
const faceCentroid = (S, f) => mul(faces[f].reduce((s, v) => add(s, S[v]), [0, 0, 0]), 1 / faces[f].length);
const at = (S, x, y) => { // vertex currently at (x, y, ~0)
  const i = S.findIndex(p => Math.abs(p[0] - x) < 1e-6 && Math.abs(p[1] - y) < 1e-6 && Math.abs(p[2]) < 1e-6);
  if (i < 0) throw new Error(`no vertex at ${x},${y}`); return i;
};
const onLine = (p, A, k) => { const v = sub(p, A); return len(sub(v, mul(k, dot(v, k)))) < 1e-6; };

function applyHinge(S, list, A, B, ang) {
  const k = norm(sub(B, A)), out = clone(S);
  for (const v of list) out[v] = rotate(S[v], A, k, ang);
  return out;
}
// Flood-fill the faces reachable from the faces around `seed` without crossing an
// edge that lies on the hinge line. Returns the vertices to move.
function flood(S, seed, A, B) {
  const k = norm(sub(B, A));
  const seen = new Uint8Array(nF), stack = [];
  faces.forEach((f, fi) => { if (f.includes(seed)) { seen[fi] = 1; stack.push(fi); } });
  while (stack.length) {
    const fi = stack.pop(), f = faces[fi];
    f.forEach((a, j) => {
      const b = f[(j + 1) % f.length];
      if (onLine(S[a], A, k) && onLine(S[b], A, k)) return;
      for (const g of edgeFaces[edgeMap.get(ekey(a, b))]) if (!seen[g]) { seen[g] = 1; stack.push(g); }
    });
  }
  const set = new Set();
  faces.forEach((f, fi) => { if (seen[fi]) f.forEach(v => { if (!onLine(S[v], A, k)) set.add(v); }); });
  return [...set].sort((a, b) => a - b);
}
const sideList = (S, pred) => S.map((p, i) => (pred(p) ? i : -1)).filter(i => i >= 0);
const facesMoved = (list) => { const s = new Set(list); return faces.map((f, fi) => (f.some(v => s.has(v)) ? fi : -1)).filter(i => i >= 0); };
// Signed angle so the moving part first rises toward +z (a valley fold seen from above).
function valleyAngle(S, list, A, B, deg) {
  const c0 = mul(list.reduce((s, v) => add(s, S[v]), [0, 0, 0]), 1 / list.length);
  const up = rotate(c0, A, norm(sub(B, A)), 10 * DEG)[2] > c0[2];
  return up ? deg : -deg;
}
function sigmaFromLevels(S, levels, dir = [0, 0, 1]) {
  return levels.map((l, f) => { const n = faceNormal(S, f); return l * (dot(n, dir) >= 0 ? 1 : -1); });
}
const round = x => Math.round(x * 1e6) / 1e6 || 0;
const roundS = S => S.map(p => p.map(round));

/* ---------------- step builder ---------------- */
let S = flat, sigma = new Array(nF).fill(0);
let levels = new Array(nF).fill(0);   // stack height order of each face in flat states (+z = higher)
const steps = [], allStates = [flat];
function step(def) { const st = { ...def, keyframes: [] }; steps.push(st); return st; }
function hingeKF(st, ops, opts = {}) {
  // ops: [{list, a, b (vertex indices) | pa, pb (points), angle (deg)}]
  let T = S;
  const out = [];
  for (const op of ops) {
    if (op.translate) {
      T = T.map((p, i) => (op.list.includes(i) ? add(p, op.translate) : p));
      out.push({ vertices: op.list, translate: op.translate.map(round) });
      continue;
    }
    const A = op.pa || T[op.a], B = op.pb || T[op.b];
    T = applyHinge(T, op.list, A, B, op.angle * DEG);
    const h = { vertices: op.list, angle: round(op.angle) };
    if (op.pa) h.axisPoints = [op.pa.map(round), op.pb.map(round)]; else h.axis = [op.a, op.b];
    if (op.arrow === false) h.arrow = false;
    out.push(h);
  }
  const kf = { hinges: out, ...opts.kf };
  if (opts.levels) { kf.layers = opts.levels.map(round); levels = opts.levels.slice(); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma(T).map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  return kf;
}
function positionsKF(st, T, opts = {}) {
  const kf = { positions: roundS(T), ...opts.kf };
  if (opts.levels) { kf.layers = opts.levels.map(round); levels = opts.levels.slice(); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma(T).map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  return kf;
}
function turnOverKF(st, opts = {}) {
  // Mirrors the engine's turnOver: 180 deg about the bbox centre line, levels inverted.
  const xs = S.map(p => p[0]), cx = (Math.min(...xs) + Math.max(...xs)) / 2;
  const T = S.map(p => [2 * cx - p[0], p[1], -p[2]]);
  st.keyframes.push({ turnOver: 'horizontal', ...opts.kf });
  const lv = sigma.map((s, f) => s * (faceNormal(S, f)[2] >= 0 ? 1 : -1));
  const lo = Math.min(...lv), hi = Math.max(...lv);
  sigma = lv.map((l, f) => (lo + hi - l) * (faceNormal(T, f)[2] >= 0 ? 1 : -1));
  const llo = Math.min(...levels), lhi = Math.max(...levels);
  levels = levels.map(l => llo + lhi - l);
  S = T; allStates.push(S);
}
// Fold a half of the flat sheet along a line through two vertices, then unfold.
function foldUnfold(st, a, b, pred, dur) {
  const list = sideList(S, pred);
  const ang = valleyAngle(S, list, S[a], S[b], 180);
  const moved = facesMoved(list);
  hingeKF(st, [{ list, a, b, angle: ang }], { kf: { duration: dur }, levels: faces.map((_, f) => (moved.includes(f) ? 1 : 0)) });
  hingeKF(st, [{ list, a, b, angle: -ang }], { kf: { duration: dur }, levels: new Array(nF).fill(0) });
}

/* ---------------- STEP 1 — precrease diagonals (colored side up) ---------------- */
{
  const st = step({
    title: 'Crease the diagonals',
    instruction: 'Start colored side up. Valley fold in half along one diagonal and unfold, then along the other diagonal and unfold.',
    camera: { position: [0.6, -3.4, 3.4], target: [0, 0, 0] },
  });
  foldUnfold(st, V.C_BL, V.C_TR, p => p[1] - p[0] > 1e-6, 1.1);
  foldUnfold(st, V.C_TL, V.C_BR, p => p[0] + p[1] > 1e-6, 1.1);
}

/* ---------------- STEP 2 — turn over, precrease midlines ---------------- */
{
  const st = step({
    title: 'Turn over and crease in half both ways',
    instruction: 'Turn the paper over (white side up). Valley fold in half edge to edge and unfold, then the other way and unfold.',
    camera: { position: [0.6, -3.4, 3.4], target: [0, 0, 0] },
  });
  turnOverKF(st, { kf: { duration: 1.3 } });
  foldUnfold(st, at(S, -1, 0), at(S, 1, 0), p => p[1] < -1e-6, 1.0);   // bottom half up
  foldUnfold(st, at(S, 0, -1), at(S, 0, 1), p => p[0] < -1e-6, 1.0);   // left half over
}

/* ---------------- STEP 3 — collapse into a preliminary base ---------------- */
{
  const st = step({
    title: 'Collapse into a preliminary base',
    instruction: 'Bring all four corners up together: the edge midpoints fold inward along the creases. Flatten so two flaps lie on each side, then lay it down with the open end toward you.',
    camera: { position: [1.5, -3.3, 2.8], target: [0, -0.1, 0.45] },
  });
  // Crease marks as seen from above (white side up): midlines valley, diagonals mountain.
  st.creases = [];
  for (const d in MID) st.creases.push({ edge: [V.O, V['K_' + d]], type: 'V' }, { edge: [V['K_' + d], V['E_' + d]], type: 'V' });
  for (const c in CORNER) st.creases.push({ edge: [V.O, V['X_' + c]], type: 'M' }, { edge: [V['X_' + c], V['C_' + c]], type: 'M' });

  // (a) 4-fold symmetric collapse. O stays on the table; with symmetry the vertex has one
  // degree of freedom: alpha = angle of each half-diagonal from the vertical. The midline
  // angle beta follows from keeping every sector 45 deg:
  //   sin(a) sin(b) cos45 + cos(a) cos(b) = cos45.
  const S0 = S;
  const Es = Object.keys(MID).map(d => V['E_' + d]), Cs = Object.keys(CORNER).map(c => V['C_' + c]);
  const az = v => Math.atan2(S0[v][1], S0[v][0]);
  // octant decomposition of every vertex in the current flat state: p = a*E + b*C
  const decomp = S0.map((p, v) => {
    if (v === V.O) return null;
    for (const [d, c] of OCTANTS) {
      const E = S0[V['E_' + d]], C = S0[V['C_' + c]];
      const det = E[0] * C[1] - E[1] * C[0];
      const a = (p[0] * C[1] - p[1] * C[0]) / det, b = (E[0] * p[1] - E[1] * p[0]) / det;
      if (a > -1e-9 && b > -1e-9) return { E: V['E_' + d], C: V['C_' + c], a, b };
    }
    throw new Error('vertex outside octants');
  });
  const c45 = Math.cos(45 * DEG);
  function collapsed(alpha) {
    const A = Math.sin(alpha) * c45, B = Math.cos(alpha);
    const beta = Math.atan2(A, B) + Math.acos(Math.min(1, c45 / Math.hypot(A, B)));
    const dirE = v => [Math.sin(beta) * Math.cos(az(v)), Math.sin(beta) * Math.sin(az(v)), Math.cos(beta)];
    const dirC = v => mul([Math.sin(alpha) * Math.cos(az(v)), Math.sin(alpha) * Math.sin(az(v)), Math.cos(alpha)], R2);
    return S0.map((p, v) => {
      if (v === V.O) return [0, 0, 0];
      const d = decomp[v];
      return add(mul(dirE(d.E), d.a), mul(dirC(d.C), d.b));
    });
  }
  const alphas = [72, 54, 38, 24, 11, 0];
  // Arrows: each corner swings up around a horizontal line through O.
  const arrows = Cs.map(c => {
    const p = S0[c], perp = [-p[1], p[0], 0];
    const pa = [0, 0, 0], pb = norm(perp);
    const ang = rotate(p, pa, pb, 10 * DEG)[2] > 0 ? 82 : -82;
    return { from: c, axisPoints: [pa, pb.map(round)], angle: ang };
  });
  alphas.forEach((a, i) => {
    const last = i === alphas.length - 1;
    positionsKF(st, collapsed(a * DEG), {
      kf: { duration: 0.42, ...(i ? { chain: true } : { arrows }) },
      // closed: each fin is two sheets back to back; push them apart (colored side out)
      sigma: last ? () => new Array(nF).fill(0.5) : null,
    });
  });

  // (b) Flatten: the four fins all hinge on the vertical line through O and the corners.
  // Swing the +y fin onto the -x fin and the -y fin onto the +x fin.
  const zA = [0, 0, 0], zB = [0, 0, 1];
  const eAt = (x, y) => Es.find(v => Math.abs(S0[v][0] - x) < 1e-6 && Math.abs(S0[v][1] - y) < 1e-6);
  const eNorth = eAt(0, 1), eSouth = eAt(0, -1), eWest = eAt(-1, 0), eEast = eAt(1, 0);
  const finN = flood(S, eNorth, zA, zB), finS = flood(S, eSouth, zA, zB);
  // Stack levels in the flattened base (+y side becomes the top when laid down).
  const cAt = (x, y) => Cs.find(v => Math.abs(S0[v][0] - x) < 1e-6 && Math.abs(S0[v][1] - y) < 1e-6);
  const cNE = cAt(1, 1), cNW = cAt(-1, 1), cSW = cAt(-1, -1), cSE = cAt(1, -1);
  const octLevel = {}; // key E,C -> level
  octLevel[eNorth + ',' + cNE] = 3; octLevel[eNorth + ',' + cNW] = 2; octLevel[eWest + ',' + cNW] = 1; octLevel[eWest + ',' + cSW] = 0;
  octLevel[eEast + ',' + cNE] = 3; octLevel[eEast + ',' + cSE] = 2; octLevel[eSouth + ',' + cSE] = 1; octLevel[eSouth + ',' + cSW] = 0;
  const levels3 = faces.map((f, fi) => {
    const [d, c] = OCTANTS[faceOctant[fi]];
    return octLevel[V['E_' + d] + ',' + V['C_' + c]];
  });
  hingeKF(st, [
    { list: finN, pa: zA, pb: zB, angle: 90 },
    { list: finS, pa: zA, pb: zB, angle: 90 },
  ], { kf: { duration: 1.2 }, sigma: T => sigmaFromLevels(T, levels3, [0, 1, 0]) });
  levels = levels3;

  // (c) Lay it down, open end (the corners) toward the viewer.
  // Rotate about the x axis through O, then slide so the base ends centred on the table.
  const all = S.map((_, i) => i);
  hingeKF(st, [
    { list: all, pa: [0, 0, 0], pb: [1, 0, 0], angle: 90 },
    { list: all, translate: [0, R2 / 2, 0] },
  ], { kf: { duration: 1.2 } });
  st.result = 'Preliminary base: open end toward you, colored side out.';
}


/* ---------------- shared helpers for steps 4-8 ---------------- */
const CORNER_IDS = Object.keys(CORNER).map(c => V['C_' + c]);
const octOf = fi => OCTANTS[faceOctant[fi]];
// Corner of the quarter currently on top of the stack.
function topCorner() {
  const hi = Math.max(...levels);
  return V['C_' + octOf(levels.indexOf(hi))[1]];
}
// The two edge midpoints E adjacent to a corner, with their K, and the other corner each E touches.
function sides(C) {
  const cName = labels[C].slice(2);
  return OCTANTS.filter(([d, c]) => c === cName).map(([d]) => {
    const other = OCTANTS.find(([d2, c2]) => d2 === d && c2 !== cName)[1];
    return { E: V['E_' + d], K: V['K_' + d], Cin: V['C_' + other] };
  }).sort((a, b) => S[a.E][0] - S[b.E][0]);           // left first
}
const Xof = C => V['X_' + labels[C].slice(2)];
// 2-D overlap (positive area) of two flat faces, separating-axis test.
function overlap(T, f, g) {
  const P = faces[f].map(v => T[v]), Q = faces[g].map(v => T[v]);
  for (const poly of [P, Q]) for (let i = 0; i < poly.length; i++) {
    const a = poly[i], b = poly[(i + 1) % poly.length], n = [a[1] - b[1], b[0] - a[0]];
    const pr = pts => pts.map(p => p[0] * n[0] + p[1] * n[1]);
    const p = pr(P), q = pr(Q);
    if (Math.max(...p) <= Math.min(...q) + 1e-6 || Math.max(...q) <= Math.min(...p) + 1e-6) return false;
  }
  return true;
}
// New stack levels after flat-folding `moved` faces onto the stack (order reverses).
function stackFold(T, moved, base = null) {
  const ms = new Set(moved), out = levels.slice();
  if (base === null) {
    base = -Infinity;
    faces.forEach((_, f) => { if (!ms.has(f) && moved.some(m => overlap(T, f, m))) base = Math.max(base, levels[f]); });
    if (base === -Infinity) base = Math.min(...moved.map(m => levels[m])) - 1;
  }
  const maxM = Math.max(...moved.map(m => levels[m]));
  moved.forEach(m => { out[m] = base + 1 + (maxM - levels[m]); });
  return out;
}
const facesOf = list => { const s = new Set(list); return faces.map((f, fi) => (f.some(v => s.has(v)) ? fi : -1)).filter(i => i >= 0); };
function flatKF(st, ops, newLevels, kf = {}) {
  hingeKF(st, ops, { kf, levels: newLevels });
}
// Kite fold: both lower edges of the top quarter to its centre line (each flap = the
// top quarter's triangle + the inner flap's triangle behind it, one shared hinge).
function kiteFold(st, C, dur) {
  const sd = sides(C);
  const ops = sd.map(({ E, K }) => {
    const list = flood(S, E, S[C], S[K]);
    return { list, a: C, b: K, angle: valleyAngle(S, list, S[C], S[K], 180) };
  });
  let T = S; ops.forEach(o => { T = applyHinge(T, o.list, T[o.a], T[o.b], o.angle * DEG); });
  let lv = levels;
  ops.forEach(o => { const save = levels; levels = lv; lv = stackFold(T, facesOf(o.list)); levels = save; });
  flatKF(st, ops, lv, { duration: dur });
  return ops;
}
// Fold the top triangle down through all layers along K_left - K_right.
function triangleFold(st, C, dur) {
  const [l, r] = sides(C);
  const list = flood(S, V.O, S[l.K], S[r.K]);
  const op = { list, a: l.K, b: r.K, angle: valleyAngle(S, list, S[l.K], S[r.K], 180) };
  const T = applyHinge(S, list, S[l.K], S[r.K], op.angle * DEG);
  flatKF(st, [op], stackFold(T, facesOf(list)), { duration: dur });
  return op;
}
function undo(st, ops, prevLevels, dur) {
  flatKF(st, ops.slice().reverse().map(o => ({ ...o, angle: -o.angle })), prevLevels, { duration: dur });
}
// Sphere intersection |P-P1|=r1, |P-P2|=r2, |P-P3|=r3, root nearest `prev`.
function trilaterate(P1, r1, P2, r2, P3, r3, prev) {
  const d = len(sub(P2, P1)), ex = norm(sub(P2, P1));
  const i = dot(ex, sub(P3, P1));
  const eyRaw = sub(sub(P3, P1), mul(ex, i)), j = len(eyRaw), ey = mul(eyRaw, 1 / j), ez = cross(ex, ey);
  const x = (r1 * r1 - r2 * r2 + d * d) / (2 * d);
  const y = (r1 * r1 - r3 * r3 + i * i + j * j) / (2 * j) - (i / j) * x;
  const z = Math.sqrt(Math.max(0, r1 * r1 - x * x - y * y));
  const base = add(P1, add(mul(ex, x), mul(ey, y)));
  const a = add(base, mul(ez, z)), b = sub(base, mul(ez, z));
  return len(sub(a, prev)) <= len(sub(b, prev)) ? a : b;
}
// Petal fold of the top quarter. The central part (C) swings up about K_left-K_right;
// each side point E is then fixed by |E-K|, |E-C|, |E-Cin| (one degree-4 vertex per side).
function petalFold(st, C, dur) {
  const sd = sides(C), [l, r] = sd, X = Xof(C);
  const A = S[l.K], B = S[r.K], k = norm(sub(B, A));
  const ang = valleyAngle(S, [C], A, B, 180) * DEG;
  const rest = (u, v) => len(sub(flat[u], flat[v]));
  const S0 = S;
  let cur = sd.map(s => S0[s.E]);
  const states = [];
  const keep = [20, 45, 75, 105, 135, 160, 180];
  for (let th = 1; th <= 180; th++) {
    const Cp = rotate(S0[C], A, k, ang * th / 180);
    cur = sd.map((s, i) => trilaterate(S0[s.K], rest(s.E, s.K), S0[s.Cin], rest(s.E, s.Cin), Cp, rest(s.E, C), cur[i]));
    if (keep.includes(th)) {
      const T = clone(S0); T[C] = Cp; sd.forEach((s, i) => { T[s.E] = cur[i]; });
      if (th === 180) T.forEach(p => { if (Math.abs(p[2]) < 1e-6) p[2] = 0; });
      states.push(T);
    }
  }
  const end = states.at(-1);
  // Layers: the central part lands on the top triangle, the side triangles (colored side
  // up) on top of it; the inner side triangles land on the inner flaps like a kite fold.
  const central = faces.map((f, fi) => fi).filter(fi => faces[fi].includes(C) && faces[fi].includes(X));
  const frontSides = faces.map((f, fi) => fi).filter(fi => faces[fi].includes(C) && sd.some(s => faces[fi].includes(s.E)));
  const innerSides = faces.map((f, fi) => fi).filter(fi => !faces[fi].includes(C) && sd.some(s => faces[fi].includes(s.E)));
  let base = -Infinity;
  const movedSet = new Set([...central, ...frontSides]);
  faces.forEach((_, f) => { if (!movedSet.has(f) && !innerSides.includes(f) && central.some(m => overlap(end, f, m))) base = Math.max(base, levels[f]); });
  const lv = levels.slice();
  central.forEach(f => { lv[f] = base + 1; });
  frontSides.forEach(f => { lv[f] = base + 2; });
  let ibase = -Infinity;
  faces.forEach((_, f) => { if (!movedSet.has(f) && !innerSides.includes(f) && innerSides.some(m => overlap(end, f, m))) ibase = Math.max(ibase, levels[f]); });
  innerSides.forEach(f => { lv[f] = ibase + 1; });
  const arrows = [
    { from: C, axis: [l.K, r.K], angle: round(ang / DEG) },
    ...sd.map(s => ({ from: s.E, axis: [s.K, s.Cin], angle: valleyAngle(S0, [s.E], S0[s.K], S0[s.Cin], 180) })),
  ];
  const creases = [
    { edge: [l.K, X], type: 'V' }, { edge: [X, r.K], type: 'V' },
    { edge: [l.K, C], type: 'M' }, { edge: [r.K, C], type: 'M' },
  ];
  // Every keyframe carries interpolated stack levels, so offsets track the motion.
  const lv0 = levels.slice();
  states.forEach((T, i) => {
    const u = (i + 1) / states.length;
    positionsKF(st, T, {
      kf: { duration: dur / states.length, ...(i ? { chain: true } : { arrows, creases }) },
      levels: lv0.map((l, f) => l + (lv[f] - l) * u),
    });
  });
  return { creases };
}
const cam = (p, t) => ({ position: p, target: t });

/* ---------------- STEP 4 — kite fold the top layer ---------------- */
let FRONT;
{
  const st = step({
    title: 'Kite fold the top layer',
    instruction: 'Fold the lower edges of the top layer in to lie along the centre crease.',
    camera: cam([0.55, -2.3, 2.5], [0, 0, 0]),
  });
  FRONT = topCorner();
  st._levelsBefore = levels.slice();
  st._ops = kiteFold(st, FRONT, 1.6);
}
/* ---------------- STEP 5 — fold the top triangle down ---------------- */
{
  const st = step({
    title: 'Fold the top triangle down',
    instruction: 'Fold the top triangle down over the kite flaps, along the line where they end. Crease firmly through all layers.',
    camera: cam([0.55, -2.3, 2.5], [0, 0, 0]),
  });
  st._levelsBefore = levels.slice();
  st._op = triangleFold(st, FRONT, 1.5);
}
/* ---------------- STEP 6 — unfold steps 4 and 5 ---------------- */
{
  const s4 = steps[3], s5 = steps[4];
  const st = step({
    title: 'Unfold the triangle and the kite flaps',
    instruction: 'Unfold the top triangle, then unfold both kite flaps. The creases stay.',
    camera: cam([0.55, -2.3, 2.5], [0, 0, 0]),
  });
  undo(st, [s5._op], s5._levelsBefore, 1.1);
  undo(st, s4._ops, s4._levelsBefore, 1.2);
}
/* ---------------- STEP 7 — petal fold ---------------- */
{
  const st = step({
    title: 'Petal fold',
    instruction: 'Lift the bottom corner of the top layer up along the horizontal crease. The sides fold in along the kite creases; flatten.',
    camera: cam([0.7, -2.4, 2.7], [0, 0.25, 0.25]),
  });
  const { creases } = petalFold(st, FRONT, 2.6);
  st.creases = creases;
}
/* ---------------- STEP 8 — turn over, repeat the precreases on the back ---------------- */
let BACK;
{
  const st = step({
    title: 'Turn over and repeat the creases',
    instruction: 'Turn the model over. Repeat steps 4–6 on this side: kite fold, fold the triangle down, then unfold both.',
    camera: cam([0.55, -2.3, 2.5], [0, 0, 0]),
  });
  turnOverKF(st, { kf: { duration: 1.2 } });
  BACK = topCorner();
  const lv0 = levels.slice();
  const kops = kiteFold(st, BACK, 1.3);
  const lv1 = levels.slice();
  const top = triangleFold(st, BACK, 1.1);
  undo(st, [top], lv1, 0.9);
  undo(st, kops, lv0, 1.0);
}
/* ---------------- STEP 9 — petal fold the back: bird base ---------------- */
{
  const st = step({
    title: 'Petal fold: bird base',
    instruction: 'Petal fold this side as in step 7: lift the bottom corner up along the horizontal crease and fold the sides in. This is the bird base.',
    camera: cam([0.7, -2.6, 3.0], [0, 0.3, 0.2]),
  });
  const { creases } = petalFold(st, BACK, 2.6);
  st.creases = creases;
}

/* ---------------- checks ---------------- */
// Outside colors: every face visible from above (nothing higher overlaps it) must show
// the colored side up; every face visible from below, colored side down.
function exposedColors(T, lv, label) {
  const up = [], down = [];
  faces.forEach((_, f) => {
    const others = faces.map((_, g) => g).filter(g => g !== f && overlap(T, f, g));
    if (others.every(g => lv[g] < lv[f])) up.push(f);
    if (others.every(g => lv[g] > lv[f])) down.push(f);
  });
  const bad = [...up.filter(f => faceNormal(T, f)[2] <= 0), ...down.filter(f => faceNormal(T, f)[2] >= 0)];
  console.log(`${label}: ${up.length} faces visible from above, ${down.length} from below -> ${bad.length ? 'WRONG COLOR on faces ' + bad : 'all colored side out'}`);
  if (bad.length) process.exitCode = 1;
}
exposedColors(S, levels, 'bird base');
const rest = edges.map(([a, b]) => len(sub(flat[a], flat[b])));
let worst = 0;
allStates.forEach((T, si) => edges.forEach(([a, b], e) => {
  const r = Math.abs(len(sub(T[a], T[b])) - rest[e]) / rest[e];
  worst = Math.max(worst, r);
  if (r > 1e-6) console.warn(`state ${si}: edge ${labels[a]}-${labels[b]} off by ${(r * 100).toFixed(4)}%`);
}));
const end = S;
console.log(`states: ${allStates.length}, worst edge error in keyframes: ${(worst * 100).toExponential(2)}%`);
console.log('final extents:', ['x', 'y', 'z'].map((n, k) => `${n} ${Math.min(...end.map(p => p[k])).toFixed(3)}..${Math.max(...end.map(p => p[k])).toFixed(3)}`).join('  '));

/* ---------------- crease assignment from the folding sequence ----------------
   First time each edge is folded, record valley/mountain relative to the FRONT side. */
const assign = edges.map((e, i) => (edgeFaces[i].length === 1 ? 'B' : 'F'));
{
  const sgn = (T, e) => {
    const [f1, f2] = edgeFaces[e];
    const fv = faces[f1];
    let a, b;
    for (let j = 0; j < fv.length; j++) { const p = fv[j], q = fv[(j + 1) % fv.length]; if (ekey(p, q) === ekey(...edges[e])) { a = p; b = q; } }
    const n1 = faceNormal(T, f1), n2 = faceNormal(T, f2);
    if (dot(n1, n2) > Math.cos(1 * DEG)) return 0;
    return Math.sign(dot(cross(n1, n2), sub(T[b], T[a])));
  };
  // Calibrate with step 1's first fold: valley seen from the front (colored, up) side.
  const ref = sgn(allStates[1], edgeOf('O', 'X_TR'));
  allStates.forEach(T => edges.forEach((_, e) => {
    if (assign[e] !== 'F') return;
    const s = sgn(T, e);
    if (s) assign[e] = s === ref ? 'V' : 'M';
  }));
}

/* ---------------- emit ---------------- */
const model = {
  name: 'Flapping Bird',
  creasePattern: {
    file_spec: 1.1,
    file_creator: 'origami/authoring/flapping-bird.mjs',
    frame_classes: ['creasePattern'],
    vertices_coords: coords.map(p => p.map(round)),
    vertices_labels: labels,
    faces_vertices: faces,
    edges_vertices: edges,
    edges_assignment: assign,
  },
  steps: steps.map(({ result, _levelsBefore, _ops, _op, ...s }) => s),
};
const json = JSON.stringify(model);
const block = `MODELS.flappingBird = ${json};`;
const html = fs.readFileSync(HTML, 'utf8');
const B = '/* BEGIN GENERATED MODEL: flappingBird — written by authoring/flapping-bird.mjs; edit that script, not this block */';
const E = '/* END GENERATED MODEL: flappingBird */';
const i0 = html.indexOf(B), i1 = html.indexOf(E);
if (i0 < 0 || i1 < 0) throw new Error('markers not found in index.html');
fs.writeFileSync(HTML, html.slice(0, i0 + B.length) + '\n' + block + '\n' + html.slice(i1));
console.log(`wrote ${json.length} bytes of model data (${nV} vertices, ${edges.length} edges, ${nF} faces, ${steps.length} steps)`);
