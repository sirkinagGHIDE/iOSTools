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

/* ---------------- crease pattern ----------------
   The base pattern (bird base creases, 17 vertices, 24 triangles) is fixed. Later steps
   need extra creases (reverse folds); those are "cuts": straight segments, given in flat
   sheet coordinates, that split existing faces. A step asks for a cut with requireCut()
   in its current folded state; the first time, the cut is mapped back to the flat sheet,
   recorded, and the whole sequence is recomputed with the refined pattern (a restart).
   New vertices are appended, so base vertex indices never change. */
const KD = 2 - R2;          // |O K| : K on each half-midline, where the kite creases land
const XD = 1 - 1 / R2;      // X on each half-diagonal (inner-square side midpoint), |O X| = sqrt2 - 1
const CORNER = { BL: [-1, -1], BR: [1, -1], TR: [1, 1], TL: [-1, 1] };
const MID = { B: [0, -1], R: [1, 0], T: [0, 1], L: [-1, 0] };
// Octant = triangle (O, E_d, C_c); each split into 3 rigid triangles by the
// inner-square side K_d-X_c and the kite crease C_c-K_d.
const OCTANTS = [['B', 'BL'], ['L', 'BL'], ['L', 'TL'], ['T', 'TL'], ['T', 'TR'], ['R', 'TR'], ['R', 'BR'], ['B', 'BR']];
const round = x => Math.round(x * 1e6) / 1e6 || 0;
const ekey = (a, b) => (a < b ? a + ',' + b : b + ',' + a);
const cross2 = (a, b) => a[0] * b[1] - a[1] * b[0];
const sub2 = (a, b) => [a[0] - b[0], a[1] - b[1]];
const BASE = (() => {
  const labels = [], coords = [], V = {}, faces = [], octant = [];
  const addV = (l, p) => { V[l] = coords.length; labels.push(l); coords.push(p); };
  addV('O', [0, 0]);
  for (const c in CORNER) addV('C_' + c, CORNER[c]);
  for (const d in MID) addV('E_' + d, MID[d]);
  for (const d in MID) addV('K_' + d, [MID[d][0] * KD, MID[d][1] * KD]);
  for (const c in CORNER) addV('X_' + c, [CORNER[c][0] * XD, CORNER[c][1] * XD]);
  const area2 = f => { let a = 0; for (let i = 0; i < f.length; i++) { const p = coords[f[i]], q = coords[f[(i + 1) % f.length]]; a += p[0] * q[1] - q[0] * p[1]; } return a; };
  const addF = (f, oct) => { if (area2(f) < 0) f.reverse(); faces.push(f); octant.push(oct); };
  OCTANTS.forEach(([d, c], oi) => {
    const O = V.O, K = V['K_' + d], X = V['X_' + c], C = V['C_' + c], E = V['E_' + d];
    addF([O, K, X], oi); addF([K, C, X], oi); addF([K, E, C], oi);
  });
  return { labels, coords, V, faces, octant };
})();
const NB = BASE.labels.length;               // base vertices keep indices 0..NB-1
const baseFaces = BASE.faces;

// Current (refined) pattern. Rebuilt by buildCP() at the start of every pass.
let labels, coords, V, faces, faceParent, faceOctant, nV, nF, edgeMap, edges, edgeFaces, flexEdges, vBary, flat;
const edgeOf = (la, lb) => edgeMap.get(ekey(V[la], V[lb]));
function onSeg2(p, a, b) {
  const ab = sub2(b, a), ap = sub2(p, a), L = Math.hypot(ab[0], ab[1]);
  if (Math.abs(cross2(ab, ap)) / L > 1e-9) return false;
  const t = (ab[0] * ap[0] + ab[1] * ap[1]) / (L * L);
  return t > 1e-9 && t < 1 - 1e-9;
}
function inPoly(p, P) { // strictly inside a convex CCW polygon
  for (let i = 0; i < P.length; i++) if (cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])) < 1e-9) return false;
  return true;
}
function buildCP(cuts) {
  labels = BASE.labels.slice(); coords = BASE.coords.map(p => p.slice());
  faces = BASE.faces.map(f => f.slice()); faceParent = faces.map((_, i) => i); faceOctant = BASE.octant.slice();
  const flexKeys = new Set(), count = {};
  const ensureVertex = (p, name) => {
    const i = coords.findIndex(q => Math.hypot(q[0] - p[0], q[1] - p[1]) < 1e-7);
    if (i >= 0) return i;
    for (const f of faces) for (let j = 0; j < f.length; j++) {
      const a = f[j], b = f[(j + 1) % f.length];
      if (!onSeg2(p, coords[a], coords[b])) continue;
      const v = coords.length; coords.push(p.slice());
      count[name] = (count[name] || 0) + 1; labels.push(name + count[name]);
      for (const g of faces) for (let k = 0; k < g.length; k++) {
        const u = g[k], w = g[(k + 1) % g.length];
        if ((u === a && w === b) || (u === b && w === a)) { g.splice(k + 1, 0, v); break; }
      }
      return v;
    }
    throw new Error(`cut ${name}: point ${p} is not on any edge`);
  };
  for (const cut of cuts) for (const sg of cut.segs) {
    const ip = ensureVertex(sg.p, cut.name), iq = ensureVertex(sg.q, cut.name);
    const mid = [(sg.p[0] + sg.q[0]) / 2, (sg.p[1] + sg.q[1]) / 2];
    const fi = faces.findIndex(f => f.includes(ip) && f.includes(iq) && inPoly(mid, f.map(v => coords[v])));
    if (fi < 0) { if (cut.flex) flexKeys.add(ekey(ip, iq)); continue; }     // lies on an existing edge
    const f = faces[fi], i = f.indexOf(ip), j = f.indexOf(iq);
    const [lo, hi] = i < j ? [i, j] : [j, i];
    faces[fi] = f.slice(lo, hi + 1);
    faces.push([...f.slice(hi), ...f.slice(0, lo + 1)]); faceParent.push(faceParent[fi]); faceOctant.push(faceOctant[fi]);
    if (cut.flex) flexKeys.add(ekey(ip, iq));
  }
  // No three consecutive collinear vertices at the start of a loop (the renderer takes the
  // face normal from the first three).
  faces = faces.map(f => {
    for (let r = 0; r < f.length; r++) {
      const g = [...f.slice(r), ...f.slice(0, r)];
      if (Math.abs(cross2(sub2(coords[g[1]], coords[g[0]]), sub2(coords[g[2]], coords[g[0]]))) > 1e-6) return g;
    }
    throw new Error('degenerate face');
  });
  nV = coords.length; nF = faces.length;
  V = {}; labels.forEach((l, i) => { V[l] = i; });
  edgeMap = new Map(); edges = []; edgeFaces = [];
  faces.forEach((f, fi) => f.forEach((a, j) => {
    const b = f[(j + 1) % f.length], k = ekey(a, b);
    if (!edgeMap.has(k)) { edgeMap.set(k, edges.length); edges.push([Math.min(a, b), Math.max(a, b)]); edgeFaces.push([]); }
    edgeFaces[edgeMap.get(k)].push(fi);
  }));
  flexEdges = new Set([...flexKeys].map(k => edgeMap.get(k)));
  // Barycentric position of every added vertex inside a base triangle: while the base
  // triangles are still rigid (steps 1-9) added vertices just follow them.
  vBary = [];
  for (let v = NB; v < nV; v++) {
    const p = coords[v];
    let best = null;
    baseFaces.forEach((f, bf) => {
      const [A, B, C] = f.map(u => coords[u]);
      const d = cross2(sub2(B, A), sub2(C, A));
      const w1 = cross2(sub2(p, A), sub2(C, A)) / d, w2 = cross2(sub2(B, A), sub2(p, A)) / d, w0 = 1 - w1 - w2;
      if (Math.min(w0, w1, w2) > -1e-9 && !best) best = { f: bf, w: [w0, w1, w2] };
    });
    if (!best) throw new Error('added vertex outside the sheet');
    vBary[v] = best;
  }
  flat = coords.map(p => [p[0], p[1], 0]);
}
const CUTS = [];
class Restart extends Error {}

function main() {
buildCP(CUTS);

/* ---------------- state helpers ---------------- */
const clone = S => S.map(p => p.slice());
// Added vertices follow their base triangle (valid while base triangles are rigid).
function followBase(T) {
  for (let v = NB; v < nV; v++) {
    const { f, w } = vBary[v], [a, b, c] = baseFaces[f];
    T[v] = add(add(mul(T[a], w[0]), mul(T[b], w[1])), mul(T[c], w[2]));
  }
  return T;
}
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
  const alphas = [80, 72, 64, 56, 48, 40, 32, 25, 18, 12, 6, 0];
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
      kf: { duration: 2.52 / alphas.length, ...(i ? { chain: true } : { arrows }) },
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
      states.push(followBase(T));
    }
  }
  const end = states.at(-1);
  // Layers: the central part lands on the top triangle, the side triangles (colored side
  // up) on top of it; the inner side triangles land on the inner flaps like a kite fold.
  const bf = fi => baseFaces[faceParent[fi]];
  const central = faces.map((f, fi) => fi).filter(fi => bf(fi).includes(C) && bf(fi).includes(X));
  const frontSides = faces.map((f, fi) => fi).filter(fi => bf(fi).includes(C) && sd.some(s => bf(fi).includes(s.E)));
  const innerSides = faces.map((f, fi) => fi).filter(fi => !bf(fi).includes(C) && sd.some(s => bf(fi).includes(s.E)));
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

exposedColors(S, levels, 'bird base');

/* ---------------- shared helpers for steps 10-14 ---------------- */
// Ask for a new crease along a line (or a segment) through the faces picked by opt.faces,
// as they lie in the current (flat) folded state. The first call records the crease in
// sheet coordinates and restarts the whole computation with the refined pattern.
function requireCut(name, opt) {
  if (CUTS.some(c => c.name === name)) return;
  const segs = [];
  faces.forEach((f, fi) => {
    if (!opt.faces(fi)) return;
    if (Math.abs(Math.abs(faceNormal(S, fi)[2]) - 1) > 1e-6) throw new Error(`cut ${name}: face ${fi} is not flat`);
    const P = f.map(v => S[v]);
    let ar = 0; for (let i = 0; i < P.length; i++) ar += cross2(P[i], P[(i + 1) % P.length]);
    const sg = Math.sign(ar);
    const A = opt.line ? opt.line.p : opt.seg[0];
    const D = opt.line ? opt.line.d : sub2(opt.seg[1], opt.seg[0]);
    let t0 = opt.line ? -Infinity : 0, t1 = opt.line ? Infinity : 1;
    for (let i = 0; i < P.length; i++) {
      const e = sub2(P[(i + 1) % P.length], P[i]);
      const c0 = sg * cross2(e, sub2(A, P[i])), c1 = sg * cross2(e, D);
      if (Math.abs(c1) < 1e-12) { if (c0 < 1e-9) t1 = -Infinity; continue; }
      const t = -c0 / c1;
      if (c1 > 0) t0 = Math.max(t0, t); else t1 = Math.min(t1, t);
    }
    if ((t1 - t0) * Math.hypot(D[0], D[1]) < 1e-6) return;
    const toFlat = X => {          // affine map folded face -> flat sheet
      for (let j = 1; j < f.length - 1; j++) {
        const a = f[0], b = f[j], c = f[j + 1];
        const d = cross2(sub2(S[b], S[a]), sub2(S[c], S[a]));
        if (Math.abs(d) < 1e-9) continue;
        const w1 = cross2(sub2(X, S[a]), sub2(S[c], S[a])) / d, w2 = cross2(sub2(S[b], S[a]), sub2(X, S[a])) / d;
        return [0, 1].map(k => coords[a][k] + w1 * (coords[b][k] - coords[a][k]) + w2 * (coords[c][k] - coords[a][k]));
      }
      throw new Error('degenerate face');
    };
    segs.push({ p: toFlat([A[0] + t0 * D[0], A[1] + t0 * D[1]]), q: toFlat([A[0] + t1 * D[0], A[1] + t1 * D[1]]) });
  });
  if (!segs.length) throw new Error(`cut ${name} crosses no face`);
  CUTS.push({ name, flex: !!opt.flex, segs });
  throw new Restart(name);
}
const allFaces = () => faces.map((_, fi) => fi);
const finFaces = d => allFaces().filter(fi => OCTANTS[faceOctant[fi]][0] === d);   // the E_d "fin"
const vertsOf = fl => [...new Set(fl.flatMap(fi => faces[fi]))].sort((a, b) => a - b);
const xyEq = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-6;
const inSet = (v, set) => faces.some((f, fi) => set.has(fi) && f.includes(v));
// Smallest integer levels that keep the order of every pair of overlapping faces (flat
// state T): fewer distinct levels means thinner stacks and smaller offsets.
// Levels for keyframe state T of a fold from (TA, lvA) to (TB, lvB), u in 0..1. A face
// that turns over during the fold keeps its level in lvA until it has turned (its normal
// changed side), then takes its level in lvB: the layers of a flap that turns over swap
// heights while the flap stands near vertical, never while it lies tilted. Other faces
// blend.
function foldLevels(T, TA, lvA, TB, lvB, u) {
  return allFaces().map(f => {
    const nA = faceNormal(TA, f)[2], sA = nA >= 0, sB = faceNormal(TB, f)[2] >= 0, sT = faceNormal(T, f)[2] >= 0;
    // A face standing vertical in TA has no side yet: it is on its final side as soon as it tilts that way.
    if (Math.abs(nA) < 1e-3) return sT === sB ? lvB[f] : lvA[f];
    if (sA === sB) return lvA[f] + (lvB[f] - lvA[f]) * u;
    return sT === sA ? lvA[f] : lvB[f];
  });
}
// Final levels of a fold that ends flat, read off the geometry: for each pair of faces
// that overlap in the flat result Tflat, compare their heights over the shared area in
// Tnear (the last state before flat); where that is undecided, keep the order of lv.
// fallback(f, g), if given, decides pairs the geometry leaves open (true: f above g).
function physLevels(Tnear, Tflat, lv, late = [], fallback = null) {
  const aff = (f, T, U) => {           // 2-D point of face f in T -> 3-D point in U
    const [i, j, k] = faces[f], o = T[i], e1 = sub2(T[j], o), e2 = sub2(T[k], o), det = cross2(e1, e2);
    return p => { const d = sub2(p, o), s1 = cross2(d, e2) / det, s2 = cross2(e1, d) / det;
      return add(U[i], add(mul(sub(U[j], U[i]), s1), mul(sub(U[k], U[i]), s2))); };
  };
  const inside = (f, p) => { const P = faces[f].map(v => Tflat[v]); let sg = 0;
    for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])); if (Math.abs(c) < 1e-9) return false; if (sg && Math.sign(c) !== sg) return false; sg = Math.sign(c); }
    return true; };
  const above = new Map();             // "f,g" -> true when f is above g
  const F = allFaces();
  for (const f of F) for (const g of F) if (f < g && overlap(Tflat, f, g)) {
    const pf = aff(f, Tflat, Tnear), pg = aff(g, Tflat, Tnear), P = faces[f].map(v => Tflat[v]);
    let dz = 0, n = 0;
    for (let a = 1; a < 12; a++) for (let b = 1; a + b < 12; b++) for (let t = 1; t < P.length - 1; t++) {
      const q = add(add(mul(P[0], (12 - a - b) / 12), mul(P[t], a / 12)), mul(P[t + 1], b / 12));
      if (inside(g, q)) { dz += pf(q)[2] - pg(q)[2]; n++; }
    }
    const up = n && Math.abs(dz / n) > 1e-4 ? dz > 0 : fallback ? fallback(f, g) : lv[f] > lv[g];
    above.set(f + ',' + g, up); above.set(g + ',' + f, !up);
  }
  // Pairs that do not overlap flat but do overlap (seen from above) in the states that
  // already carry the final levels: order them by their real heights there.
  const zOn = (f, T) => { const [i, j, k] = faces[f], nn = cross(sub(T[j], T[i]), sub(T[k], T[i]));
    return q => (Math.abs(nn[2]) < 1e-9 ? null : T[i][2] - (nn[0] * (q[0] - T[i][0]) + nn[1] * (q[1] - T[i][1])) / nn[2]); };
  const insideT = (f, T, p) => { const P = faces[f].map(v => T[v]); let sg = 0;
    for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])); if (Math.abs(c) < 1e-9) return false; if (sg && Math.sign(c) !== sg) return false; sg = Math.sign(c); }
    return true; };
  for (const T of late.slice().reverse()) for (const f of F) for (const g of F) {
    if (f >= g || above.has(f + ',' + g) || !overlap(T, f, g)) continue;
    const zf = zOn(f, T), zg = zOn(g, T), P = faces[f].map(v => T[v]);
    let dz = 0, n = 0;
    for (let a = 1; a < 12; a++) for (let b = 1; a + b < 12; b++) for (let t = 1; t < P.length - 1; t++) {
      const q = add(add(mul(P[0], (12 - a - b) / 12), mul(P[t], a / 12)), mul(P[t + 1], b / 12));
      if (!insideT(g, T, q)) continue;
      const u = zf(q), w = zg(q); if (u === null || w === null) continue;
      dz += u - w; n++;
    }
    if (n && Math.abs(dz / n) > 1e-4) { above.set(f + ',' + g, dz > 0); above.set(g + ',' + f, dz < 0); }
  }
  const out = new Array(nF).fill(0), state = new Array(nF).fill(0);
  const visit = f => {                 // longest path from the bottom
    if (state[f] === 2) return out[f];
    if (state[f] === 1) throw new Error('physLevels: cyclic layer order');
    state[f] = 1;
    let m = -1;
    for (const g of F) if (g !== f && above.get(f + ',' + g)) m = Math.max(m, visit(g));
    state[f] = 2; return (out[f] = m + 1);
  };
  F.forEach(visit);
  return out;
}
function compactLevels(lv, T) {
  const order = allFaces().sort((f, g) => lv[f] - lv[g]), out = new Array(nF).fill(0);
  order.forEach((f, i) => {
    let m = -1;
    for (let j = 0; j < i; j++) { const g = order[j]; if (round(lv[g]) < round(lv[f]) && out[g] > m && overlap(T, f, g)) m = out[g]; }
    out[f] = m + 1;
  });
  return out;
}
const reflectIn = (p, A, k) => { const v = sub(p, A); return add(A, sub(mul(k, 2 * dot(v, k)), v)); };   // in-plane line A + t k
// Signed angle (radians) about unit axis k that turns direction u into w.
function angleAbout(k, u, w) {
  const up = sub(u, mul(k, dot(u, k))), wp = sub(w, mul(k, dot(w, k)));
  return Math.atan2(dot(k, cross(up, wp)), dot(up, wp));
}
const upAngle = (p, A, B, deg) => (rotate(p, A, norm(sub(B, A)), deg / 2 * DEG)[2] > p[2] + 1e-9 ? deg : -deg);
const legFacesOf = Cl => { const bs = new Set(baseFaces.map((f, i) => (f.includes(Cl) ? i : -1)).filter(i => i >= 0)); return fi => bs.has(faceParent[fi]); };
function bisect(f, lo, hi, it = 60) { let flo = f(lo); for (let i = 0; i < it; i++) { const m = (lo + hi) / 2, fm = f(m); if ((fm < 0) === (flo < 0)) { lo = m; flo = fm; } else hi = m; } return (lo + hi) / 2; }
// Root of f nearest x0 within +-span (scan for a sign change, then bisect).
function rootNear(f, x0, span, n = 720) {
  let best = null;
  for (let i = -n; i < n; i++) {
    const a = x0 + span * i / n, b = x0 + span * (i + 1) / n, fa = f(a), fb = f(b);
    if (fa === 0) { if (!best || Math.abs(a - x0) < Math.abs(best - x0)) best = a; continue; }
    if ((fa < 0) !== (fb < 0)) { const r = bisect(f, a, b); if (best === null || Math.abs(r - x0) < Math.abs(best - x0)) best = r; }
  }
  return best;
}

/* Inside reverse fold of a leg of the bird base.
   The leg's two halves belong to two "fins" (the E_d fins: pairs of octants hinged on the
   centre line). With rigid paper the reverse fold has to pass through the state where the
   leg is opened flat (the spine crease fully unfolded), so: (1) the upper fin swings over
   to the other side, opening the leg flat; (2) it swings back while the point flips up
   inside. During (2) the tip direction d is fixed by the two crease lines it hangs from
   (one in each fin): d.a = d.b = cos(angle between crease and spine). */
function reverseFoldLeg(st, Cl, dTop, dBot, side, yIn, cutName, dur) {
  const isLeg = legFacesOf(Cl);
  const Ld = [side * Math.cos(22.5 * DEG), -Math.sin(22.5 * DEG)], P0 = [0, yIn];
  requireCut(cutName, { faces: isLeg, line: { p: P0, d: Ld } });
  const top = finFaces(dTop), bot = finFaces(dBot), topS = new Set(top), botS = new Set(bot);
  const sideOf = p => Math.sign(cross2(Ld, sub2(p, P0)));
  const tipSide = sideOf(S[Cl]);
  const leg = allFaces().filter(isLeg);
  const tip = leg.filter(fi => sideOf(faceCentroid(S, fi)) === tipSide), fixed = leg.filter(fi => !tip.includes(fi));
  const onL = vertsOf(tip).filter(v => v !== Cl && Math.abs(cross2(Ld, sub2(S[v], P0))) < 1e-9);
  const Pin = onL.find(v => xyEq(S[v], P0) && inSet(v, topS) && inSet(v, botS));
  const Qtop = onL.find(v => !xyEq(S[v], P0) && inSet(v, topS)), Qbot = onL.find(v => !xyEq(S[v], P0) && inSet(v, botS));
  if ([Pin, Qtop, Qbot].includes(undefined)) throw new Error(`${cutName}: crease vertices not found`);
  const S0 = S, lv0 = levels.slice();
  const onLine = v => onL.includes(v);
  const tipTop = vertsOf(tip.filter(f => topS.has(f))).filter(v => !onLine(v));
  const tipBot = vertsOf(tip.filter(f => botS.has(f))).filter(v => !onLine(v));
  // Final layers: the point goes between the two inner layers of the leg, each half's
  // stack reversed (the half that turns over).
  const hi = Math.min(...fixed.filter(f => topS.has(f)).map(f => lv0[f]));
  const lo = Math.max(...fixed.filter(f => botS.has(f)).map(f => lv0[f]));
  const tTop = tip.filter(f => topS.has(f)).sort((a, b) => lv0[a] - lv0[b]);
  const tBot = tip.filter(f => botS.has(f)).sort((a, b) => lv0[b] - lv0[a]);
  const dl = (hi - lo) / (tTop.length + tBot.length + 1), lvEnd = lv0.slice();
  tTop.forEach((f, k) => { lvEnd[f] = hi - (k + 1) * dl; });
  tBot.forEach((f, k) => { lvEnd[f] = lo + (k + 1) * dl; });

  // (1) open: the upper fin turns over about the centre line.
  const finV = vertsOf(top), finSet = new Set(finV);
  const rot = side < 0 ? 180 : -180;                 // its outer edge lifts first
  const Topen = applyHinge(S, finV, [0, 0, 0], [0, 1, 0], rot * DEG), lvOpen = compactLevels(stackFold(Topen, top), Topen);
  hingeKF(st, [{ list: finV, pa: [0, 0, 0], pb: [0, 1, 0], angle: rot }], { kf: { duration: dur[0] }, levels: lvOpen });

  // (2) close while the point turns up inside.
  const Rphi = (p, phi) => rotate(p, [0, 0, 0], [0, 1, 0], Math.sign(rot) * phi * DEG);
  const a3 = [Ld[0], Ld[1], 0], d0 = norm(sub(S0[Cl], S0[Pin])), rl = len(sub(S0[Cl], S0[Pin])), c = dot(a3, d0);
  const ClEnd = reflectIn(S0[Cl], S0[Pin], a3), dEnd = norm(sub(ClEnd, S0[Pin]));
  const states = [];
  let dPrev = null;
  // Denser near the open state, where the tip direction has a square-root singularity.
  // Between keyframes each face turns on its own and shared corners are averaged, so long
  // segments bend the paper a little; midpoints keep that well under one layer gap.
  const PHI = [180, 177, 172, 165, 156, 145, 132, 118, 103, 88, 73, 58, 44, 31, 19, 8];
  const phis = PHI.slice(1).flatMap((p, i) => [(p + PHI[i]) / 2, p]).slice(1);
  for (const phi of phis) {
    const b3 = Rphi(a3, phi), g = dot(a3, b3), ab = cross(a3, b3);
    const x = c / (1 + g), z = Math.sqrt(Math.max(0, 1 - 2 * c * c / (1 + g))) / len(ab);
    const base = mul(add(a3, b3), x), cand = [add(base, mul(ab, z)), sub(base, mul(ab, z))];
    // One root is always d0 itself (spine on the hinge line: the leg simply stays straight,
    // as in the opening); the reverse fold is the other one.
    const d = len(sub(cand[0], d0)) >= len(sub(cand[1], d0)) ? cand[0] : cand[1];
    dPrev = d;
    const T = S0.map((p, v) => (finSet.has(v) ? Rphi(p, phi) : p.slice()));
    // each half of the point turns about its own crease line until its spine points along d
    const tb = Rphi(d0, phi), A4 = angleAbout(a3, d0, d), A1 = angleAbout(b3, tb, d);
    tipBot.forEach(v => { T[v] = rotate(S0[v], S0[Pin], a3, A4); });
    tipTop.forEach(v => { T[v] = rotate(Rphi(S0[v], phi), S0[Pin], b3, A1); });
    T[Cl] = add(S0[Pin], mul(d, rl));
    states.push(T);
  }
  console.log(`${cutName}: last sampled tip direction is ${(Math.acos(Math.min(1, dot(dPrev, dEnd))) / DEG).toFixed(1)} deg from the flat result`);
  const Tend = clone(S0);
  [...tipTop, ...tipBot, Cl].forEach(v => { Tend[v] = reflectIn(S0[v], S0[Pin], a3); });
  states.push(Tend);
  const lvFinal = physLevels(states.at(-2), Tend, lvEnd, states.slice(Math.ceil(states.length / 3) - 1, -1));
  const arrows = [{ from: Cl, axis: [Pin, Qbot], angle: upAngle(S0[Cl], S0[Pin], S0[Qbot], 170) }];
  // Faces that turn over (the fin, both halves of the point) swap levels as they pass
  // vertical (foldLevels); the others reach the final order early, while the halves of the
  // point still stand steep, not while they close onto each other.
  states.forEach((T, i) => {
    const u = Math.min(1, 3 * (i + 1) / states.length);
    positionsKF(st, T, { kf: { duration: dur[1] / states.length, ...(i ? { chain: true } : { arrows }) },
      levels: foldLevels(T, Topen, lvOpen, Tend, lvFinal, u) });
  });
  st.creases = edges.map((_, e) => e)
    .filter(e => onL.includes(edges[e][0]) && onL.includes(edges[e][1]) && edgeFaces[e].some(f => tip.includes(f)))
    .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => topS.has(f)) ? 'M' : 'V' }));
}

/* ---------------- STEP 10 — inside reverse fold: neck ---------------- */
const LEG_Y = 0.15;                       // where the reverse-fold crease meets the centre line
{
  const st = step({
    title: 'Inside reverse fold the neck',
    instruction: 'Open the layers of the left lower point, push the point up inside along the crease, and close the model again. This point becomes the neck.',
    camera: cam([0.35, -2.7, 2.6], [0, 0.25, 0.15]),
  });
  reverseFoldLeg(st, V.C_BL, 'B', 'L', -1, LEG_Y, 'NECK', [1.3, 2.4]);
  // Some of the neck's layers stand steep for a long stretch and nearly touch: keep those
  // further apart along their own normal. Chosen with the overlap checker; doing this for
  // all the neck's faces pushes others through neighbouring layers at the turn of phase 1.
  st.steepSigma = 1;
  // (Face numbers of the final crease pattern; earlier refinement passes have fewer faces.)
  st.steepFaces = [4, 5, 32, 35, 41, 42].filter(legFacesOf(V.C_BL));
}
/* ---------------- STEP 11 — inside reverse fold: tail ---------------- */
{
  const st = step({
    title: 'Inside reverse fold the tail',
    instruction: 'Do the same with the right lower point: open the layers, push the point up inside, close. This point becomes the tail.',
    camera: cam([-0.35, -2.7, 2.6], [0, 0.25, 0.15]),
  });
  reverseFoldLeg(st, V.C_TR, 'R', 'T', 1, LEG_Y, 'TAIL', [1.3, 2.4]);
}

/* ---------------- STEP 12 — inside reverse fold: head ----------------
   The neck is clamped between the body layers, and a rigid reverse fold needs the neck's
   spine opened flat at the head crease. Real paper bends a little near the tip to allow
   that; here two "flex" lines (unassigned, F) in the free part of the neck let it bend:
   the triangle (G_s, G_o, H_o) turns about the clamp line G_s-G_o by a, the sliver
   (G_s, H_o, H_s) about G_s-H_o by b, the head about H_s-H_o by h. Both sides move as
   mirror images, so H_s and the tip must stay in the neck's plane: b(a) and h(a). The
   head can turn over only where the two sides of the spine at H_s are coplanar (a*). */
const LIFT = 0.2;
{
  const st = step({
    title: 'Inside reverse fold the head',
    instruction: 'Pick the model up. Spread the layers at the tip of the neck, push the tip down inside along the crease, and flatten. This is the head.',
    camera: cam([-1.0, -1.5, 1.9], [-0.42, 0.5, 0.2]),
  });
  const Cl = V.C_BL, isLeg = legFacesOf(Cl);
  const isNeck = fi => isLeg(fi) && faces[fi].every(v => v >= NB || v === Cl);
  const top = new Set(finFaces('B')), bot = new Set(finFaces('L'));
  let neck = allFaces().filter(isNeck);
  let nT = new Set(neck.filter(f => top.has(f))), nB = new Set(neck.filter(f => bot.has(f)));
  const both = vertsOf(neck).filter(v => v !== Cl && inSet(v, nT) && inSet(v, nB));
  const Pin = both.sort((u, w) => len(sub(S[w], S[Cl])) - len(sub(S[u], S[Cl])))[0];
  const topOnly = vertsOf(neck).filter(v => inSet(v, nT) && !inSet(v, nB) && !xyEq(S[v], S[Pin]));
  const Qtop = topOnly.sort((u, w) => len(sub(S[w], S[Cl])) - len(sub(S[u], S[Cl])))[0];
  const us = norm(sub(S[Cl], S[Pin])), uo = norm(sub(S[Cl], S[Qtop]));
  const ls = len(sub(S[Cl], S[Pin])), lo_ = len(sub(S[Cl], S[Qtop]));
  const Gs = add(S[Pin], mul(us, 0.6 * ls)), Go = add(S[Qtop], mul(uo, 0.45 * lo_));
  const Hs = add(S[Pin], mul(us, 0.8 * ls));
  const out = Math.sign(cross2(us, sub2(S[Qtop], S[Pin])));
  const hd = rotate(us, [0, 0, 0], [0, 0, 1], out * 37.5 * DEG);      // head ends 75 deg from the neck
  const tH = cross2(sub2(S[Qtop], Hs), uo) / cross2(hd, uo);
  const Ho = add(Hs, mul(hd, tH));
  const oH = dot(sub(Ho, S[Qtop]), uo);
  if (!(oH > 0.45 * lo_ + 0.02 && oH < lo_ - 0.02)) throw new Error('head crease misses the neck edge');
  requireCut('HEADG', { faces: isNeck, line: { p: Gs, d: sub2(Go, Gs) } });
  requireCut('HEAD', { faces: isNeck, line: { p: Hs, d: hd } });
  requireCut('FLEX', { faces: isNeck, seg: [Gs, Ho], flex: true });
  neck = allFaces().filter(isNeck);
  nT = new Set(neck.filter(f => top.has(f))); nB = new Set(neck.filter(f => bot.has(f)));
  const vAt = (p, t, b) => vertsOf(neck).find(v => xyEq(S[v], p) && inSet(v, nT) === t && inSet(v, nB) === b);
  const vGs = vAt(Gs, true, true), vGo = vAt(Go, true, false), vHs = vAt(Hs, true, true);
  const vHr2 = vAt(Hs, true, false), vHr5 = vAt(Hs, false, true), vHo = vAt(Ho, true, false), vHo4 = vAt(Ho, false, true);
  if ([vGs, vGo, vHs, vHr2, vHr5, vHo, vHo4].includes(undefined)) { console.log({vGs, vGo, vHs, vHr2, vHr5, vHo, vHo4}, vertsOf(neck).map(v => labels[v] + ' ' + S[v].map(x => x.toFixed(3)) + ' T' + inSet(v, nT) + ' B' + inSet(v, nB))); } if ([vGs, vGo, vHs, vHr2, vHr5, vHo, vHo4].includes(undefined)) throw new Error('head crease vertices not found');

  hingeKF(st, [{ list: S.map((_, i) => i), translate: [0, 0, LIFT] }], { kf: { duration: 0.8 } });
  const S1 = S, zN = S1[vGs][2], mir = p => [p[0], p[1], 2 * zN - p[2]];
  const nA = norm(sub(S1[vGo], S1[vGs]));
  const pose = (a, b, h) => {
    const rA = p => rotate(p, S1[vGs], nA, a * DEG);
    const Ho1 = rA(S1[vHo]), nBv = norm(sub(Ho1, S1[vGs]));
    const rB = p => rotate(rA(p), S1[vGs], nBv, b * DEG);
    const Hs2 = rB(S1[vHs]), Hr = rB(S1[vHr2]), Cl2 = rB(S1[Cl]);
    return { Ho1, Hs2, Hr, Cl3: rotate(Cl2, Hs2, norm(sub(Ho1, Hs2)), h * DEG) };
  };
  const aSign = rotate(S1[vHo], S1[vGs], nA, 5 * DEG)[2] > zN ? 1 : -1;     // the upper side lifts
  // z of a point turned about a fixed axis is a sinusoid in the angle: fit it exactly.
  const sinFit = f => { const z0 = f(0), z90 = f(90), z180 = f(180), c0 = (z0 + z180) / 2, c1 = (z0 - z180) / 2, c2 = z90 - c0;
    return { c0, R: Math.hypot(c1, c2), beta: Math.atan2(c2, c1) / DEG }; };
  const bFit = a => sinFit(bb => pose(aSign * a, bb, 0).Hs2[2]);
  const margin = a => { const q = bFit(a); return q.R - Math.abs(zN - q.c0); };       // >= 0: H_s can stay in the plane
  let aHi = 1; while (margin(aHi) > 0) { aHi += 1; if (aHi > 89) throw new Error('neck never opens flat at the head crease'); }
  const aStar = bisect(margin, aHi - 1, aHi);
  // b on the branch that starts at 0 (the sliver lifts and comes back; it never flips).
  const bOf = a => { const q = bFit(a), k = Math.max(-1, Math.min(1, (zN - q.c0) / q.R)), r = Math.acos(k) / DEG;
    const c = [q.beta + r, q.beta - r].map(x => ((x + 540) % 360) - 180); return Math.abs(c[0]) <= Math.abs(c[1]) ? c[0] : c[1]; };
  // the head's other root (the first is h = 0, head straight along the spine): h = 2 beta
  const hOf = (a, b, hPrev) => { const q = sinFit(h => pose(aSign * a, b, h).Cl3[2]); let h = 2 * q.beta; while (h - hPrev > 180) h -= 360; while (h - hPrev < -180) h += 360; return h; };
  const Tof = (a, b, h) => {
    const q = pose(aSign * a, b, h), T = clone(S1);
    T[vHo] = q.Ho1; T[vHs] = q.Hs2; T[vHr2] = q.Hr; T[Cl] = q.Cl3;
    T[vHo4] = mir(q.Ho1); T[vHr5] = mir(q.Hr);
    return T;
  };
  // Levels: the head goes between the two inner layers of the neck, each side reversed.
  const lvS = levels.slice(), head = neck.filter(f => faces[f].includes(Cl));
  const hT = head.filter(f => nT.has(f)).sort((u, w) => lvS[u] - lvS[w]);
  const hB = head.filter(f => nB.has(f)).sort((u, w) => lvS[w] - lvS[u]);
  const L2 = Math.min(...neck.filter(f => nT.has(f) && !head.includes(f)).map(f => lvS[f]));
  const L5 = Math.max(...neck.filter(f => nB.has(f) && !head.includes(f)).map(f => lvS[f]));
  const dh = (L2 - L5) / (hT.length + hB.length + 1), lvE = lvS.slice();
  hT.forEach((f, k) => { lvE[f] = L2 - (k + 1) * dh; });
  hB.forEach((f, k) => { lvE[f] = L5 + (k + 1) * dh; });
  // (a) spread the neck tip open, head still straight: driven evenly in b (the motion is
  // fastest in a near a*, where b has a square-root singularity).
  const NA = 6, NB_ = 10, bStar = bOf(aStar);
  const aForB = bt => bisect(a => bOf(a) - bt, 0, aStar);
  for (let k = 1; k <= NA; k++) {
    const a = k === NA ? aStar : aForB(bStar * k / NA);
    positionsKF(st, Tof(a, bOf(a), 0), { kf: { duration: 1.1 / NA, ...(k > 1 ? { chain: true } : {}) }, levels: lvS });
  }
  console.log(`head: neck opens flat at a* = ${aStar.toFixed(2)} deg (b = ${bStar.toFixed(2)} deg, head root there ${hOf(aStar, bStar, 0).toFixed(2)} deg)`);
  // (b) close it again while the head turns over inside, driven evenly in h.
  const hEnd = hOf(1e-4, bOf(1e-4), 90);
  const aForH = ht => bisect(a => hOf(a, bOf(a), 90) - ht, 1e-6, aStar);
  const TB0 = S;                                        // opened neck, before the head turns
  const statesB = [];
  for (let k = 1; k < NB_; k++) { const a = aForH(hEnd * k / NB_); statesB.push(Tof(a, bOf(a), hOf(a, bOf(a), 90))); }
  console.log(`head: head angle at the flat end = ${hEnd.toFixed(2)} deg`);
  const Tend = clone(S1); Tend[Cl] = reflectIn(S1[Cl], S1[vHs], norm(sub(S1[vHo], S1[vHs]))); statesB.push(Tend);
  // Layers lying flat on each other near the end move together (each half of the head
  // turns over as one packet): they keep their order on the paper, i.e. along their own
  // normal, from before the head turned. That reverses each half's stack in the world.
  const onPaper = (T0, lv0, f) => lv0[f] * (faceNormal(T0, f)[2] >= 0 ? 1 : -1);
  const keepOrder = (f, g) => onPaper(S1, lvS, f) * (faceNormal(Tend, f)[2] >= 0 ? 1 : -1) > onPaper(S1, lvS, g) * (faceNormal(Tend, g)[2] >= 0 ? 1 : -1);
  const lvF = physLevels(statesB.at(-2), Tend, lvE, [], keepOrder);
  const arrows = [{ from: Cl, axis: [vHs, vHo], angle: 0 }];
  statesB.forEach((T, i) => {
    const u = (i + 1) / statesB.length;
    if (i === 0) {   // arrow starts in the opened state: from the tip around the head crease
      const T0 = S;  arrows[0].angle = upAngle(T0[Cl], T0[vHs], T0[vHo], 160) * (out < 0 ? 1 : 1);
    }
    positionsKF(st, T, { kf: { duration: 1.9 / statesB.length, ...(i ? { chain: true } : { arrows }) },
      levels: foldLevels(T, TB0, lvS, Tend, lvF, u) });
  });
  st.creases = edges.map((_, e) => e)
    .filter(e => { const [a, b] = edges[e]; return [vHs, vHr2, vHr5].includes(a) + [vHs, vHr2, vHr5].includes(b) === 1 && [vHo, vHo4].some(x => edges[e].includes(x)) && edgeFaces[e].some(f => head.includes(f)); })
    .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => nT.has(f)) ? 'M' : 'V' }));
}

/* ---------------- STEP 13 — stand up, wings down ---------------- */
let WINGS, WING_PIVOT;
{
  const st = step({
    title: 'Fold the wings down',
    instruction: 'Hold the bird upright. Fold each wing down along the crease at its base so the wings stick straight out from the body, one on each side.',
    camera: cam([1.9, -3.0, 2.2], [0, 0, 0.85]),
  });
  const ymin = Math.min(...S.map(p => p[1])), z0 = 0.32 - ymin;
  hingeKF(st, [{ list: S.map((_, i) => i), pa: [0, 0, z0], pb: [1, 0, z0], angle: 90 }], { kf: { duration: 1.4 } });
  // A wing swings out on the side of the body its layers are on: before standing up,
  // higher levels were nearer +z, which the stand-up turns toward -y.
  const meanLv = fs => fs.reduce((t, f) => t + levels[f], 0) / fs.length;
  const wing = C => {
    const [l, r] = sides(C);
    const list = flood(S, C, S[l.K], S[r.K]), k = norm(sub(S[r.K], S[l.K]));
    const wf = allFaces().filter(f => faces[f].includes(C));
    if (!wf.length) throw new Error('wing: no faces at ' + labels[C]);
    const toward = meanLv(wf) > meanLv(allFaces()) ? -1 : 1;
    const ang = (rotate(S[C], S[l.K], k, 10 * DEG)[1] - S[C][1]) * toward > 0 ? 90 : -90;
    return { list, a: l.K, b: r.K, angle: ang, toward, wf, C };
  };
  WINGS = [wing(FRONT), wing(BACK)];
  // Each wing turns as a rigid layered flap about a pivot on the outer surface of the
  // body on its side (the outermost layer there), not about its raw hinge inside the
  // stack: its layers stay apart and its root stays outside the body.
  const sideLv = allFaces().map(f => sigma[f] * faceNormal(S, f)[1]);   // upright: layers along y
  const pivotLevels = {};
  WINGS.forEach(w => {
    const s = w.toward > 0 ? Math.max(...sideLv) : Math.min(...sideLv);
    w.wf.forEach(f => { pivotLevels[f] = round(s * Math.sign(faceNormal(S, f)[1])); });
  });
  st.offsetPivot = { state: 1, levels: pivotLevels };
  WING_PIVOT = pivotLevels;
  hingeKF(st, WINGS, { kf: { duration: 1.6 } });
}
/* ---------------- STEP 14 — flap ---------------- */
{
  const st = step({
    title: 'Flap the wings',
    instruction: 'Hold the bird at the base of the neck and gently pull the tail back and forth: the wings flap.',
    camera: cam([2.3, -2.8, 1.9], [0, 0, 0.8]),
    loop: 'cycle',
    offsetPivot: { step: 13, state: 1, levels: WING_PIVOT },
  });
  // The wings beat AMP degrees above and below straight out (beat > 0: up).
  const N = 24, AMP = 34, PERIOD = 1.1, beat = k => AMP * Math.sin(2 * Math.PI * k / N);
  const wUp = w => -Math.sign(w.angle);              // rotation sense that raises wing w
  {
    const w = WINGS[0], tip = w.C, k = norm(sub(S[w.b], S[w.a]));
    if (rotate(S[tip], S[w.a], k, wUp(w) * 10 * DEG)[2] <= S[tip][2]) throw new Error('flap: wing up sense');
  }
  // The tail: pulling it back is what drives the wings down. Its tip turns a few degrees
  // in the body plane about the middle of its base crease. A flat-folded point cannot
  // do that rigidly; the paper flexes there (as the real model does), kept far inside the
  // validator's 2% edge tolerance.
  const TAIL_AMP = 4, tailTip = V.C_TR;
  const crease = [...new Set(faces.filter(f => f.includes(tailTip)).flat())].filter(v => v !== tailTip);
  const tailMoving = [tailTip, ...crease.filter(v => !labels[v].startsWith('TAIL'))].filter((v, i, a) => a.indexOf(v) === i);
  const cps = crease.filter(v => labels[v].startsWith('TAIL')).map(v => S[v]);
  let far = [cps[0], cps[0]], dmax = -1;
  for (const p of cps) for (const q of cps) if (len(sub(p, q)) > dmax) { dmax = len(sub(p, q)); far = [p, q]; }
  const piv = mul(add(far[0], far[1]), 0.5);
  const neckTipX = S[V.C_BL][0];
  // axis sense so that a positive turn moves the tail tip away from the neck (back)
  const tailAxis = Math.abs(rotate(S[tailTip], piv, [0, 1, 0], 5 * DEG)[0] - neckTipX) > Math.abs(S[tailTip][0] - neckTipX) ? [0, 1, 0] : [0, -1, 0];
  const pull = k => -TAIL_AMP * Math.sin(2 * Math.PI * k / N);   // back while the wings go down
  for (let k = 0; k < N; k++) {
    const dA = beat(k + 1) - beat(k), dT = pull(k + 1) - pull(k);
    hingeKF(st, [...WINGS.map(w => ({ ...w, angle: wUp(w) * dA, arrow: false })),
      { list: tailMoving, pa: piv, pb: add(piv, tailAxis), angle: dT, arrow: false }],
      { kf: { duration: PERIOD / N, ...(k ? { chain: true } : {}) } });
  }
  st.creases = [];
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
    if (assign[e] !== 'F' || flexEdges.has(e)) return;     // flex lines stay F (no crease)
    const s = sgn(T, e);
    if (s) assign[e] = s === ref ? 'V' : 'M';
  }));
}

return { steps, assign };
} // main

/* ---------------- run (restarting whenever a step refines the crease pattern) ---------------- */
let run;
for (let pass = 1; ; pass++) {
  try { run = main(); break; } catch (e) {
    if (!(e instanceof Restart)) throw e;
    console.log(`pass ${pass}: added crease "${e.message}", recomputing`);
    if (pass > 20) throw new Error('too many passes');
  }
}
const { steps, assign } = run;

/* ---------------- emit ---------------- */
// A crease mark given on a base edge that later creases split becomes its pieces.
function expandCrease(c) {
  const [a, b] = c.edge;
  if (edgeMap.has(ekey(a, b))) return [c];
  const A = coords[a], B = coords[b], L2 = (B[0] - A[0]) ** 2 + (B[1] - A[1]) ** 2;
  const on = coords.map((p, v) => ({ v, t: ((p[0] - A[0]) * (B[0] - A[0]) + (p[1] - A[1]) * (B[1] - A[1])) / L2, d: Math.abs(cross2(sub2(B, A), sub2(p, A))) }))
    .filter(o => o.d < 1e-9 && o.t > -1e-9 && o.t < 1 + 1e-9).sort((x, y) => x.t - y.t);
  const out = [];
  for (let i = 0; i + 1 < on.length; i++) {
    if (!edgeMap.has(ekey(on[i].v, on[i + 1].v))) throw new Error(`crease ${labels[a]}-${labels[b]} cannot be expanded`);
    out.push({ ...c, edge: [on[i].v, on[i + 1].v] });
  }
  return out;
}
const fixCreases = list => list && list.flatMap(expandCrease);
steps.forEach(st => {
  if (st.creases) st.creases = fixCreases(st.creases);
  st.keyframes.forEach(kf => { if (kf.creases) kf.creases = fixCreases(kf.creases); });
});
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
