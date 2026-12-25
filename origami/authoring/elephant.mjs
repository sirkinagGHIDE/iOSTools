#!/usr/bin/env node
/* Authoring script for the Elephant model (Spanish traditional; diagram by Aaron Walden).

   Computes the crease pattern and every fold state with exact geometry, then
   writes the model data into ../index.html between the
   "BEGIN GENERATED MODEL: elephant" / "END GENERATED MODEL" markers.

   Run:  node origami/authoring/elephant.mjs
   The HTML tool itself needs no build step; this script is only how the data
   was produced. Vertex indices in the output come from the labels below.

   Model space: sheet on the table in the XY plane, -1..1, x right, y away from
   the viewer, z up. Front (colored) side = +z face normal when flat. */

import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const highs = await createRequire(path.join(HERE, 'package.json'))('highs')();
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
// Corner levels (settleCorners, as in the spider): from this step on (1-based), the flat
// keyframe states get per-corner levels so faces tilt a little (at most MAX_TILT) and rest
// on what is really under them, instead of each lying flat at its highest point.
const SETTLE_FROM = 17, MAX_TILT = 5, RAMP_TILT = 60, GRAVITY = 0.01, TOP_W = 8;   // TOP_W: weight on the topmost corner, so crease ties do not inflate the stack
const LAYER = +fs.readFileSync(path.join(HERE, '..', 'index.html'), 'utf8').match(/const LAYER_EPS = ([0-9.]+);/)[1];

function main() {
buildCP(CUTS);
const SETTLE = [];
function record(kf) { if (steps.length >= SETTLE_FROM && !kf.noSettle) SETTLE.push({ kf, T: S, levels: levels.slice(), center: kf.center === true ? CENTER : (kf.center || false), freeze: kf.freeze ? (Array.isArray(kf.freeze) ? new Set(kf.freeze) : true) : false }); }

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
let levels = new Array(nF).fill(0);
let CENTER = true;   // after the model is folded in half: the height (layers above the floor) its thin parts are drawn to   // stack height order of each face in flat states (+z = higher)
const steps = [], allStates = [flat];
function step(def) { const st = { ...def, keyframes: [] }; steps.push(st); return st; }
// In a flat state, faces joined across an unfolded crease are one piece of paper: give
// them one height (the higher one needs), so no step shows along the crease. Overlapping
// faces keep their order. If the order cannot hold with the pieces level, keep the input.
function seamLevels(lv, T) {
  if (!T.every(p => Math.abs(p[2]) < 1e-6)) return lv;
  const par = [...Array(nF).keys()], find = x => (par[x] === x ? x : (par[x] = find(par[x])));
  const up = f => faceNormal(T, f)[2] > 0;
  edges.forEach((ed, e) => {
    const fl = edgeFaces[e];
    if (fl.length !== 2 || up(fl[0]) !== up(fl[1])) return;
    const A = T[ed[0]], k = norm(sub(T[ed[1]], A));
    const side = f => Math.sign(cross(k, sub(faceCentroid(T, f), A))[2]);
    if (side(fl[0]) !== side(fl[1])) par[find(fl[0])] = find(fl[1]);
  });
  const below = [];                 // [lower, upper] pairs of overlapping faces
  for (let f = 0; f < nF; f++) for (let g = f + 1; g < nF; g++) {
    if (round(lv[f]) === round(lv[g]) || !overlap(T, f, g)) continue;
    below.push(lv[f] < lv[g] ? [f, g] : [g, f]);
  }
  if (below.some(([a, b]) => find(a) === find(b))) return lv;
  const h = new Array(nF).fill(0);
  for (let it = 0; it <= nF + 1; it++) {
    let ch = false;
    for (const [a, b] of below) if (h[find(b)] < h[find(a)] + 1) { h[find(b)] = h[find(a)] + 1; ch = true; }
    if (!ch) return [...Array(nF).keys()].map(f => h[find(f)]);
  }
  return lv;                        // a cycle: the pieces cannot all lie level
}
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
  if (opts.levels) { levels = seamLevels(opts.levels, T).slice(); kf.layers = levels.map(round); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma(T).map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  record(kf);
  return kf;
}
function positionsKF(st, T, opts = {}) {
  const kf = { positions: roundS(T), ...opts.kf };
  if (opts.levels) { levels = seamLevels(opts.levels, T).slice(); kf.layers = levels.map(round); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma(T).map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  record(kf);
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
  const keep = [12, 25, 38, 50, 62, 75, 90, 105, 120, 135, 150, 165, 180];   // dense: the small faces of later creases follow the motion closely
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
function reverseFoldLeg(st, Cl, dTop, dBot, side, yIn, creaseDeg, cutName, dur) {
  const isLeg = legFacesOf(Cl);
  const Ld = [side * Math.cos(creaseDeg * DEG), -Math.sin(creaseDeg * DEG)], P0 = [0, yIn];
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
  // Both ends on the scale the flat keyframes are drawn with (seamLevels), so the faces
  // that do not move keep their height through the fold.
  const lvFinal = seamLevels(physLevels(states.at(-2), Tend, lvEnd, states.slice(Math.ceil(states.length / 3) - 1, -1)), Tend);
  const lvOpenS = seamLevels(lvOpen, Topen);
  const arrows = [{ from: Cl, axis: [Pin, Qbot], angle: upAngle(S0[Cl], S0[Pin], S0[Qbot], 170) }];
  // Faces that turn over (the fin, both halves of the point) swap levels as they pass
  // vertical (foldLevels); the others reach the final order early, while the halves of the
  // point still stand steep, not while they close onto each other.
  states.forEach((T, i) => {
    const u = Math.min(1, 3 * (i + 1) / states.length);
    positionsKF(st, T, { kf: { duration: dur[1] / states.length, ...(i ? { chain: true } : { arrows }) },
      levels: foldLevels(T, Topen, lvOpenS, Tend, lvFinal, u) });
  });
  st.creases = edges.map((_, e) => e)
    .filter(e => onL.includes(edges[e][0]) && onL.includes(edges[e][1]) && edgeFaces[e].some(f => tip.includes(f)))
    .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => topS.has(f)) ? 'M' : 'V' }));
}

// Precrease: valley fold the whole lower point (both layers together) up along the line
// the reverse fold will use. Same crease, same outline, one rigid hinge.
function valleyFoldLeg(st, Cl, side, yIn, creaseDeg, cutName, dur) {
  const isLeg = legFacesOf(Cl);
  const Ld = [side * Math.cos(creaseDeg * DEG), -Math.sin(creaseDeg * DEG)], P0 = [0, yIn];
  requireCut(cutName, { faces: isLeg, line: { p: P0, d: Ld } });
  const sideOf = p => Math.sign(cross2(Ld, sub2(p, P0)));
  const tipSide = sideOf(S[Cl]);
  const tip = allFaces().filter(isLeg).filter(fi => sideOf(faceCentroid(S, fi)) === tipSide);
  const onLn = v => Math.abs(cross2(Ld, sub2(S[v], P0))) < 1e-6;
  const list = vertsOf(tip).filter(v => !onLn(v));
  const A = [P0[0], P0[1], 0], B = [P0[0] + Ld[0], P0[1] + Ld[1], 0];
  const ang = valleyAngle(S, list, A, B, 180);
  const T = applyHinge(S, list, A, B, ang * DEG);
  hingeKF(st, [{ list, pa: A, pb: B, angle: ang }], { kf: { duration: dur }, levels: compactLevels(stackFold(T, tip), T) });
  const tipS = new Set(tip);
  st.creases = edges.map((_, e) => e)
    .filter(e => onLn(edges[e][0]) && onLn(edges[e][1]) && edgeFaces[e].some(f => tipS.has(f)))
    .map(e => ({ edge: edges[e], type: 'V' }));
}

/* ---------------- ELEPHANT STEPS ---------------- */
const dump = () => { if (!process.env.DUMP) return;
  console.log(labels.map((l, v) => `${l}: ${S[v].map(x => x.toFixed(3)).join(',')}`).join('\n'));
  faces.forEach((f, fi) => console.log(fi, 'lv', levels[fi], 'oct', OCTANTS[faceOctant[fi]].join('/'), 'c', faceCentroid(S, fi).slice(0, 2).map(x => x.toFixed(2)).join(','), 'n', faceNormal(S, fi)[2].toFixed(0), f.map(v => labels[v]).join(' '))); };
// The reverse folds of the two lower points all hinge from the petal hinge line, so the
// star is square: four points of the same length from one centre.
const ARM_Y = 1 - 1 / R2;                 // the petal hinge line (y of K and X in the bird base)
// Mountain fold: the moved stack turns over and goes underneath what it overlaps.
function stackUnder(T, moved) {
  const ms = new Set(moved), out = levels.slice();
  let base = Infinity;
  faces.forEach((_, f) => { if (!ms.has(f) && moved.some(m => overlap(T, f, m))) base = Math.min(base, levels[f]); });
  if (base === Infinity) base = Math.max(...moved.map(m => levels[m])) + 1;
  const minM = Math.min(...moved.map(m => levels[m]));
  moved.forEach(m => { out[m] = base - 1 - (levels[m] - minM); });
  return out;
}
// Fold the front fin of a leg that sticks out sideways up about the hinge line.
function finUpOp(C, fa, fb, T, lv) {
  const leg = allFaces().filter(legFacesOf(C));
  const mean = d => { const fl = leg.filter(f => OCTANTS[faceOctant[f]][0] === d); return fl.reduce((t, f) => t + levels[f], 0) / fl.length; };
  const front = mean(fa) > mean(fb) ? fa : fb;
  const fin = leg.filter(f => OCTANTS[faceOctant[f]][0] === front);
  const list = vertsOf(fin).filter(v => Math.abs(S[v][1] - ARM_Y) > 1e-7);
  const pa = [0, ARM_Y, 0], pb = [1, ARM_Y, 0];
  const angle = valleyAngle(S, list, pa, pb, 180);
  const T2 = applyHinge(T, list, pa, pb, angle * DEG);
  const save = levels; levels = lv; const lv2 = stackFold(T2, fin); levels = save;
  return { op: { list, pa, pb, angle }, T: T2, lv: lv2 };
}
const LEGS = [[V.C_BL, 'B', 'L', -1, 'ARML'], [V.C_TR, 'R', 'T', 1, 'ARMR']];

/* ---------------- STEP 10 — fold the back flap down behind ---------------- */
{
  const st = step({
    title: 'Fold the back flap down behind',
    instruction: 'Turn the model over. Fold the upper flap down along the horizontal crease, then turn the model back. (In hand you can just mountain fold the back flap down.) The model is a diamond again, with a point at the top and at the bottom.',
    camera: cam([0, -2.4, 2.9], [0, 0.15, 0.05]),
  });
  turnOverKF(st, { kf: { duration: 1.2 } });
  const list = flood(S, V.C_TL, S[V.K_T], S[V.K_L]);
  const ang = valleyAngle(S, list, S[V.K_T], S[V.K_L], 180);
  const T = applyHinge(S, list, S[V.K_T], S[V.K_L], ang * DEG);
  hingeKF(st, [{ list, a: V.K_T, b: V.K_L, angle: ang }], { kf: { duration: 1.4 }, levels: compactLevels(stackFold(T, facesOf(list)), T) });
  turnOverKF(st, { kf: { duration: 1.2 } });
  exposedColors(S, levels, 'back flap down');
}

/* ---------------- STEP 11 — reverse fold the legs out (precrease) ---------------- */
let precrease;
{
  const st = step({
    title: 'Fold the lower points out',
    instruction: 'Fold the right lower point up and out to the right along a crease from the centre at 45 degrees, so it sticks straight out to the side. Do the same on the left. This is only to make the creases.',
    camera: cam([0, -2.4, 2.9], [0, 0.1, 0.1]),
  });
  const S0 = S, lv0 = levels.slice(), k0 = st.keyframes.length;
  let cr = [];
  for (const [C, fa, fb, sd, name] of [LEGS[1], LEGS[0]]) { valleyFoldLeg(st, C, sd, ARM_Y, 45, name, 1.4); cr = [...cr, ...st.creases]; }
  st.creases = cr;
  const n = st.keyframes.length;
  precrease = { st, S0, lv0, states: allStates.slice(allStates.length - n), creases: cr };
  exposedColors(S, levels, 'thin star');
}

/* ---------------- STEP 12 — unfold the side points ---------------- */
{
  const st = step({
    title: 'Unfold the side points',
    instruction: 'Pull both side points back down to where they were. The model is a diamond again, now with the reverse fold creases.',
    camera: cam([0, -2.4, 2.9], [0, 0.1, 0.1]),
  });
  const { st: fw, S0, lv0, states } = precrease, kfs = fw.keyframes;
  let lastPos = false;
  for (let i = kfs.length - 1; i >= 0; i--) {
    const kf = kfs[i], prev = i ? states[i - 1] : S0, prevLv = i ? kfs[i - 1].layers : lv0;
    const dur = kf.duration;
    if (kf.hinges) {
      const ops = kf.hinges.slice().reverse().map(h => ({ list: h.vertices, ...(h.axisPoints ? { pa: h.axisPoints[0], pb: h.axisPoints[1] } : { a: h.axis[0], b: h.axis[1] }), angle: -h.angle }));
      hingeKF(st, ops, { kf: { duration: dur }, levels: prevLv });
      lastPos = false;
    } else {
      positionsKF(st, prev, { kf: { duration: dur, ...(lastPos ? { chain: true } : {}) }, levels: prevLv });
      lastPos = true;
    }
  }
  S = S0; levels = lv0.slice();
  st.creases = precrease.creases;
}

/* ---------------- STEP 13 — reverse petal fold each side ---------------- */
{
  const st = step({
    title: 'Reverse petal fold the sides',
    instruction: 'Using the creases, swing the right lower point out to the right again, and lift its front layer up above the horizontal crease so the point opens into a wide diamond. Repeat on the left. The model is a four-pointed star.',
    camera: cam([0, -2.4, 2.9], [0, 0.15, 0.05]),
  });
  let cr = [];
  for (const [C, fa, fb, sd, name] of [LEGS[1], LEGS[0]]) {
    reverseFoldLeg(st, C, fa, fb, sd, ARM_Y, 45, name, [0.9, 1.6]); cr = [...cr, ...st.creases];
    const r = finUpOp(C, fa, fb, S, levels);
    hingeKF(st, [r.op], { kf: { duration: 1.2 }, levels: compactLevels(r.lv, r.T) });
  }
  st.creases = cr;
  exposedColors(S, levels, 'star');
}

/* ---------------- STEP 12 — fold the side points in to the centre ---------------- */
const ARMS = [V.C_BL, V.C_TR];
{
  const st = step({
    title: 'Fold the side points to the centre',
    instruction: 'Fold the tip of each side point in to the centre of the star, creasing halfway along the point.',
    camera: cam([0, -2.4, 2.9], [0, 0.15, 0.05]),
  });
  for (const C of ARMS) {
    const sd = Math.sign(S[C][0]);
    requireCut('MID' + (sd < 0 ? 'L' : 'R'), { faces: legFacesOf(C), line: { p: [sd * 0.5, ARM_Y], d: [0, 1] } });
  }
  const ops = [];
  let T = S, lv = levels;
  for (const C of ARMS) {
    const sd = Math.sign(S[C][0]), leg = allFaces().filter(legFacesOf(C));
    const list = vertsOf(leg).filter(v => S[v][0] * sd > 0.5 + 1e-7);
    const pa = [sd * 0.5, 0, 0], pb = [sd * 0.5, 1, 0];
    const angle = valleyAngle(S, list, pa, pb, 180);
    T = applyHinge(T, list, pa, pb, angle * DEG);
    const save = levels; levels = lv; lv = stackFold(T, facesOf(list)); levels = save;
    ops.push({ list, pa, pb, angle });
  }
  hingeKF(st, ops, { kf: { duration: 1.4 }, levels: compactLevels(lv, T) });
  exposedColors(S, levels, 'points in');
  if (process.env.DUMP === '13') dump();
}

/* ---------------- STEP 13 — fold each side point in half lengthwise: the legs ---------------- */
// Half width of the leg strips: the widest corners of the folded side points are ARM_Y
// from the centre line, so creases at half that bring them exactly onto it.
const STRIP_W = ARM_Y / 2;
{
  const st = step({
    title: 'Narrow the side points into strips',
    fullLift: true,   // the flaps keep their stack height while they stand, clear of the front petal
    instruction: 'On each folded side point, fold the top edge down and the bottom edge up so they meet near the horizontal centre line. Each side becomes a narrow strip: these are the front legs.',
    camera: cam([0, -2.2, 2.6], [0, 0.25, 0.05]),
  });
  for (const C of ARMS) for (const sg of [1, -1]) {
    requireCut('STRIP' + (C === V.C_BL ? 'L' : 'R') + (sg > 0 ? 'T' : 'B'), { faces: legFacesOf(C), line: { p: [0, ARM_Y + sg * STRIP_W], d: [1, 0] } });
  }
  const ops = [];
  let T = S, lv = levels;
  for (const C of ARMS) for (const sg of [1, -1]) {
    const leg = allFaces().filter(legFacesOf(C)), y0 = ARM_Y + sg * STRIP_W;
    const list = vertsOf(leg).filter(v => (S[v][1] - y0) * sg > 1e-7);
    const pa = [0, y0, 0], pb = [1, y0, 0];
    const angle = valleyAngle(S, list, pa, pb, 180);
    T = applyHinge(T, list, pa, pb, angle * DEG);
    const save = levels; levels = lv; lv = stackFold(T, facesOf(list)); levels = save;
    ops.push({ list, pa, pb, angle });
  }
  hingeKF(st, ops, { kf: { duration: 1.6 }, levels: compactLevels(lv, T) });
  exposedColors(S, levels, 'strips');
}
/* ---------------- STEP 16 — turn over, fold the middle point down to the centre line ---------------- */
// After turning over, the top of the stack is the triangle from the centre of the paper (O)
// down to the leg line. Its point folds down onto the leg line (all its layers together:
// they share the point), leaving a small triangle that points at the centre line.
const isOFace = (() => { const bs = new Set(baseFaces.map((f, i) => (f.includes(V.O) ? i : -1)).filter(i => i >= 0)); return fi => bs.has(faceParent[fi]); })();
{
  const st = step({
    title: 'Turn over, fold the middle point down',
    fullLift: true,   // the point keeps its stack height while it stands, clear of the layers under it
    instruction: 'Turn the model over. Fold the point of the triangle in the middle down so its tip touches the horizontal centre line, between the legs.',
    camera: cam([0, -2.2, 2.6], [0, 0.25, 0.05]),
  });
  turnOverKF(st, { kf: { duration: 1.2 } });
  const yO = S[V.O][1], y0 = (yO + ARM_Y) / 2;
  requireCut('TRI', { faces: isOFace, line: { p: [0, y0], d: [1, 0] } });
  const list = vertsOf(allFaces().filter(isOFace)).filter(v => S[v][1] > y0 + 1e-7);
  const pa = [0, y0, 0], pb = [1, y0, 0];
  const angle = valleyAngle(S, list, pa, pb, 180);
  const T = applyHinge(S, list, pa, pb, angle * DEG);
  hingeKF(st, [{ list, pa, pb, angle }], { kf: { duration: 1.4 }, levels: compactLevels(stackFold(T, facesOf(list)), T) });
  exposedColors(S, levels, 'middle point down');
}
let HALF_UP = null, S16 = null, LV16 = null;   // S16/LV16: the model at the end of step 16                      // vertices of the upper half once folded in half (step 17)
/* ---------------- STEP 17 — fold in half, legs inside, and lay it on its side ---------------- */
// The legs' folded side faces the table, so the halves fold down, away from the viewer:
// the middle rises while they close (the model ends standing on its legs), then it tips
// over onto its side and turns so the legs point down and the head (the top point) right.
{
  const st = step({
    hidden: true,   // computed only for the geometry the later steps start from; not shown
    title: 'Fold in half, legs inside',
    instruction: 'Fold the model in half along its length, folding both halves down and away from you so the legs end up inside. Lay it on its side and turn it so the legs point down: the long point on the right will be the head and trunk, the point on the left the hind leg.',
    camera: cam([1.7, -2.0, 1.6], [0, 0.3, 0.2]),
  });
  const S0 = S, lv0 = levels.slice();
  S16 = S; LV16 = levels.slice();
  const right = S0.map((p, v) => v).filter(v => S0[v][0] > 1e-7), left = S0.map((p, v) => v).filter(v => S0[v][0] < -1e-7);
  const fR = facesOf(right), fL = facesOf(left), isR = allFaces().map(f => fR.includes(f));
  HALF_UP = new Set(right);
  const GAP = LAYER;
  const rotY = (p, ang) => [p[0] * Math.cos(ang) + p[2] * Math.sin(ang), p[1], -p[0] * Math.sin(ang) + p[2] * Math.cos(ang)];
  const reach = Math.max(...S0.map(p => Math.abs(p[0])));
  // Each half turns PHI down about the spine (a hair short of vertical, so no face is ever
  // exactly on edge at a keyframe), then the whole model tips over A2 onto the left half.
  const PHI = 89.5, A2 = -90.5;
  const halves = (phi, a) => S0.map(p => rotY(p[0] > 1e-7 ? rotY(p, phi) : p[0] < -1e-7 ? rotY(p, -phi) : p.slice(), a));
  // The end pose, flat on its side: the left half below (outside down), the right half on
  // top. Its corner levels are solved first (settleCorners, as at the end of the run), so
  // the layers can be draped through the whole fold, not only once it is down.
  let flatT = S0.map(p => rotY(p[0] > 1e-7 ? rotY(p, 90 * DEG) : p[0] < -1e-7 ? rotY(p, -90 * DEG) : p.slice(), -90 * DEG));
  { const xs = flatT.map(p => p[0]), cx = (Math.min(...xs) + Math.max(...xs)) / 2; flatT = flatT.map(p => [p[0] - cx, p[1], 0]); }
  const maxL = Math.max(...fL.map(f => lv0[f])), minL = Math.min(...fL.map(f => lv0[f])), minR = Math.min(...fR.map(f => lv0[f]));
  const lvEnd = allFaces().map(f => (isR[f] ? maxL - minL + 1 + lv0[f] - minR : maxL - lv0[f]));
  const Lfin = seamLevels(compactLevels(lvEnd, flatT), flatT);
  const probe = { kf: {}, T: flatT, levels: Lfin };
  settleCorners([probe], faces, edges, edgeFaces, new Set(), faceNormal, renderPieces(faces, []), new Map());
  const dEnd = new Map((probe.kf.corners || []).map(([f, ...c]) => [f, c]));
  const hc = allFaces().map(f => faces[f].map((_, j) => Lfin[f] + (dEnd.get(f)?.[j] ?? 0)));  // corner heights, layers
  // The plane the halves meet on: between the top of the lower half and the bottom of the upper.
  const topL = Math.max(...fL.flatMap(f => hc[f])), botR = Math.min(...fR.flatMap(f => hc[f]));
  const zmid = (topL + botR) / 2;
  console.log(`fold in half: draped ${Math.max(...hc.flat()).toFixed(1)} layers thick (flat levels ${Math.max(...Lfin)}), halves meet at ${zmid.toFixed(1)}`);
  // Each corner's offset along its half's outside normal, from that plane; it turns rigidly
  // with the half. Written as corner levels (the engine takes them along the face normal
  // times the sign of its z, so each keyframe stores them with that sign).
  const nEnd = allFaces().map(f => (faceNormal(flatT, f)[2] >= 0 ? 1 : -1));
  const oOut = allFaces().map(f => hc[f].map(h => (isR[f] ? 1 : -1) * (h - zmid)));
  const rel = allFaces().map(f => nEnd[f] * (isR[f] ? 1 : -1));     // +1: face normal points out of its half
  const foldCorners = T => allFaces().map(f => { const sg = faceNormal(T, f)[2] >= 0 ? 1 : -1; return [f, ...oOut[f].map(o => Math.round(o * rel[f] * sg * 100) / 100 || 0)]; });
  const zeroSig = () => new Array(nF).fill(0);
  const lowest = T => Math.min(...T.map(p => p[2]));
  const lift = zmid * GAP;
  const downAngle = (p, A, B, deg) => (rotate(p, A, norm(sub(B, A)), deg / 2 * DEG)[2] < p[2] - 1e-9 ? deg : -deg);
  const tipL = left.reduce((a, v) => (S0[v][0] < S0[a][0] ? v : a)), tipR = right.reduce((a, v) => (S0[v][0] > S0[a][0] ? v : a));
  const arrows = [tipL, tipR].map(v => ({ from: v, axis: [V.C_TL, V.C_BR], angle: downAngle(S0[v], S0[V.C_TL], S0[V.C_BR], 160) }));
  const N1 = 16;
  for (let i = 1; i <= N1; i++) {
    const phi = (PHI * i / N1) * DEG;
    let T = halves(phi, 0);
    T = T.map(p => [p[0], p[1], p[2] - lowest(T) + lift]);
    const kf = positionsKF(st, T, { kf: { duration: 1.8 / N1, noSettle: true, ...(i > 1 ? { chain: true } : { arrows }) }, sigma: zeroSig });
    kf.corners = foldCorners(T);
  }
  // tip over onto the left half; the legs swing out to +x
  const N2 = 12;
  for (let i = 1; i < N2; i++) {
    const a = (A2 * i / N2) * DEG;
    let T = halves(PHI * DEG, a);
    const xs = T.map(p => p[0]), cx = (Math.min(...xs) + Math.max(...xs)) / 2, zl = lowest(T);
    T = T.map(p => [p[0] - cx, p[1], p[2] - zl + lift]);
    const kf = positionsKF(st, T, { kf: { duration: 1.4 / N2, chain: true, noSettle: true }, sigma: zeroSig });
    kf.corners = foldCorners(T);
  }
  positionsKF(st, flatT, { kf: { duration: 1.4 / N2, chain: true }, levels: Lfin });
  exposedColors(S, levels, 'half');
  // quarter turn: legs down, head right
  const xs = S.map(p => p[0]), ys = S.map(p => p[1]);
  const c = [(Math.min(...xs) + Math.max(...xs)) / 2, (Math.min(...ys) + Math.max(...ys)) / 2, 0];
  hingeKF(st, [{ list: S.map((p, v) => v), pa: c, pb: add(c, [0, 0, 1]), angle: -90, arrow: false }], { kf: { duration: 1.2 } });
}
/* ---------------- STEPS 18-20 — open, fold the legs in half, reverse fold head and hind leg ---------------- */
// Both points hang from the back (the fold of step 17). An inside reverse fold of a closed
// two-sided point is not possible with rigid paper (its two crease lines coincide, so the
// point could only fold outside as one piece): the model opens flat (18), the legs are
// folded in half while it is open (19), and it closes again while both points turn down
// inside, each half of a point turning about its own crease line (20).
// The layers keep their draped heights (corner offsets carried with each face) all through.
const TRUNK_Y = 0.25;                     // the trunk hangs to this height, then runs forward and turns down to the floor as the nose
const HIND_X = -0.13, HEAD_X = 0.3;       // where the creases leave the back: the rear crease close to the middle, so the rear point hangs long and the tail sits high
{
  const st = step({
    hidden: true,
    title: 'Open the model',
    instruction: 'Open the model out flat again, inside up. The legs lie across the middle as one band.',
    camera: cam([0.5, -2.3, 2.3], [0, 0.35, 0.1]),
  });
  const yS = S[V.C_TL][1];
  const PTS = [[V.C_TL, HIND_X, [-1, -1], 'HIND'], [V.C_BR, HEAD_X, [1, -1], 'HEAD']].map(([C, xp, dd, name]) => {
    const Ld = [dd[0] / R2, dd[1] / R2], P0 = [xp, yS];
    requireCut(name, { faces: legFacesOf(C), line: { p: P0, d: Ld } });
    return { C, Ld, P0, name };
  });
  let S0 = S, lv0 = levels.slice();
  const GAP = LAYER;
  const isUp = allFaces().map(f => faces[f].some(v => HALF_UP.has(v)));
  const upV = vertsOf(allFaces().filter(f => isUp[f])), upF = allFaces().filter(f => isUp[f]);
  const axA = [0, yS, 0], axK = [1, 0, 0];
  const Rp = (p, phi) => rotate(p, axA, axK, -phi * DEG);      // the upper half, opened by phi
  const Rd = (d, phi) => rotate(d, [0, 0, 0], axK, -phi * DEG);
  // Draped heights (layers) of the closed model now and after the fold; the hinge sits in
  // the middle of the thickness, so both halves rest on the table when the model is open.
  // center: the model lies folded in half on its side: thin parts rest in the middle of its
  // thickness, between the halves, not on the table. fixed: faces whose corner heights are given.
  const drape = (T, L, center = false, fixed = null) => { const probe = { kf: {}, T, levels: L, center, fixed };
    settleCorners([probe], faces, edges, edgeFaces, new Set(), faceNormal, renderPieces(faces, []), new Map());
    const d = new Map((probe.kf.corners || []).map(([f, ...c]) => [f, c]));
    return allFaces().map(f => faces[f].map((_, j) => L[f] + (d.get(f)?.[j] ?? 0))); };
  // The heights the viewer holds the model at after each settled keyframe, as the settle pass
  // will find them: a fold with frozen layers keeps the faces it did not move where they were.
  let Hheld = null;
  const heldAfterFreeze = (T0, pinOK = () => true) => {
    const still = allFaces().filter(f => faces[f].every(v => len(sub(S[v], T0[v])) < 1e-9) && pinOK(f));
    Hheld = drape(S, levels, CENTER, new Map(still.map(f => [f, Hheld[f]])));
  };
  // Heights (layers, per corner) for a flat state T: faces in `fixed` keep the heights given
  // there (raised as a whole only if something under them would stick through), every other
  // face rests one layer above the highest of what lies under it, in the order `order`.
  // What lies under a face is measured where it is: the under-face's height at the face's
  // corners that it covers, and at its own corners that the face covers.
  const inPoly = (P, q) => { let c = false; for (let i = 0, j = P.length - 1; i < P.length; j = i++) {
    if ((P[i][1] > q[1]) !== (P[j][1] > q[1]) && q[0] < P[j][0] + (P[i][0] - P[j][0]) * (q[1] - P[j][1]) / (P[i][1] - P[j][1])) c = !c; } return c; };
  const heightAt = (T, g, hg, q) => {          // height of face g at point q (fan of triangles from its first corner)
    const P = faces[g].map(v => T[v]);
    for (let j = 1; j < P.length - 1; j++) {
      const a = P[0], b = P[j], c = P[j + 1];
      const d = (b[1] - c[1]) * (a[0] - c[0]) + (c[0] - b[0]) * (a[1] - c[1]);
      if (Math.abs(d) < 1e-14) continue;
      const l1 = ((b[1] - c[1]) * (q[0] - c[0]) + (c[0] - b[0]) * (q[1] - c[1])) / d;
      const l2 = ((c[1] - a[1]) * (q[0] - c[0]) + (a[0] - c[0]) * (q[1] - c[1])) / d;
      const l3 = 1 - l1 - l2;
      if (l1 > -1e-6 && l2 > -1e-6 && l3 > -1e-6) return l1 * hg[0] + l2 * hg[j] + l3 * hg[j + 1];
    }
    return Math.max(...hg);
  };
  const under = (T, f, g, hg) => {              // highest point of g (heights hg) inside f
    const F = faces[f].map(v => T[v]), G = faces[g].map(v => T[v]);
    const shrink = (P, k) => { const c = P.reduce((s, p) => [s[0] + p[0] / P.length, s[1] + p[1] / P.length], [0, 0]); return P.map(p => [c[0] + (p[0] - c[0]) * k, c[1] + (p[1] - c[1]) * k]); };
    let m = -Infinity;
    shrink(F, 0.999).forEach(q => { if (inPoly(G, q)) m = Math.max(m, heightAt(T, g, hg, q)); });
    shrink(G, 0.999).forEach((q, j) => { if (inPoly(F, q)) m = Math.max(m, hg[j]); });
    return m === -Infinity ? Math.max(...hg) : m;
  };
  const stackOn = (T, order, fixed) => {
    const h = allFaces().map(f => (fixed.has(f) ? fixed.get(f).slice() : null));
    const seq = allFaces().slice().sort((a, b) => order[a] - order[b]);
    seq.forEach((f, i) => {
      let m = -Infinity;
      for (let j = 0; j < i; j++) { const g = seq[j]; if (order[g] < order[f] && !(fixed.has(f) && fixed.has(g)) && overlap(T, f, g)) m = Math.max(m, under(T, f, g, h[g]) + 1); }
      if (h[f]) { const lo = Math.min(...h[f]); if (m > lo) h[f] = h[f].map(x => x + m - lo); }
      else h[f] = faces[f].map(() => (m === -Infinity ? 0 : m));
    });
    return h;
  };
  // The hinge plane, in layers: where the halves meet while the model is closed or the points
  // turn (so each point pivots between the halves), mid-thickness when it lies open (so both
  // halves rest on the table).
  let hS = drape(S0, lv0), zh = Math.max(...hS.flat()) / 2;
  const meet = (h, skip) => { const body = allFaces().filter(f => !skip.includes(f));
    return (Math.max(...body.filter(f => !isUp[f]).flatMap(f => h[f])) + Math.min(...body.filter(f => isUp[f]).flatMap(f => h[f]))) / 2; };
  let zmS = meet(hS, []);
  const smooth = u => { const t = Math.min(1, Math.max(0, u)); return t * t * (3 - 2 * t); };
  // offset of each corner along its face's own normal, from the hinge plane zr
  const local = (T, h, zr) => allFaces().map(f => { const nz = faceNormal(T, f)[2] >= 0 ? 1 : -1; return h[f].map(x => (x - zr) * nz); });
  // Heights with each half moved off the plane zr (weight c), as a whole, so its layers keep
  // their order: thin parts that sagged across the plane while flat must not stick into the
  // other half while the halves stand apart. Faces in skip stay as they are.
  const apart = (h, zr, c, skip) => {
    const body = allFaces().filter(f => !skip.includes(f));
    const up = Math.max(0, zr - Math.min(...body.filter(f => isUp[f]).flatMap(f => h[f]))) * c;
    const dn = Math.max(0, Math.max(...body.filter(f => !isUp[f]).flatMap(f => h[f])) - zr) * c;
    return allFaces().map(f => (skip.includes(f) ? h[f] : h[f].map(x => x + (isUp[f] ? up : -dn))));
  };
  const zeroSig = () => new Array(nF).fill(0);
  // Keyframe with corner offsets o (face-local, layers), lifted onto the table.
  const kfWith = (st, T, o, kfOpts) => {
    let lowZ = Infinity;
    allFaces().forEach(f => { const nz = faceNormal(T, f)[2]; faces[f].forEach((v, j) => { lowZ = Math.min(lowZ, T[v][2] + o[f][j] * nz * GAP); }); });
    const T2 = T.map(p => [p[0], p[1], p[2] - lowZ]);
    const kf = positionsKF(st, T2, { kf: { noSettle: true, ...kfOpts }, sigma: zeroSig });
    kf.corners = allFaces().map(f => { const sg = faceNormal(T2, f)[2] >= 0 ? 1 : -1; return [f, ...o[f].map(x => Math.round(x * sg * 100) / 100 || 0)]; });
    return kf;
  };
  // (18) open: the upper half turns up and over about the back
  const N1 = 11;
  const footV = [...HALF_UP].reduce((a, v) => (S0[v][1] < S0[a][1] ? v : a));      // a foot of the upper half
  const upArrow = { from: footV, axis: [V.C_TL, V.C_BR], angle: upAngle(S0[footV], S0[V.C_TL], S0[V.C_BR], 170) };
  // The open model is a flat state of its own: draped afresh, so the thin parts that sagged
  // while closed lie on the table again instead of tilting up with their half.
  const Topen = S0.map((p, v) => (upV.includes(v) ? Rp(p, 180) : p.slice()));
  const lvOpen = seamLevels(compactLevels(stackFold(Topen, upF), Topen), Topen);
  const hO = drape(Topen, lvOpen);
  const mix = (a, b, u) => allFaces().map(f => a[f].map((x, j) => x + (b[f][j] - x) * u));
  for (let i = 1; i <= N1; i++) {
    const phi = 180 * i / N1, T = S0.map((p, v) => (upV.includes(v) ? Rp(p, phi) : p.slice()));
    const zr = zmS + (zh - zmS) * smooth((phi - 60) / 120), c = smooth(phi / 30) * (1 - smooth((phi - 120) / 60));
    kfWith(st, T, mix(local(S0, apart(hS, zr, c, []), zr), local(Topen, hO, zr), smooth((phi - 90) / 90)), { duration: 1.6 / N1, ...(i > 1 ? { chain: true } : { arrows: [upArrow] }) });
  }

  // (19) fold the legs in half toward the head. Each leg hangs from the body only along the
  // line it folds on (from the back down to the K point), so its hind half simply turns
  // over about that line onto its head half.
  const st19 = step({
    title: 'Turn over and fold the legs in half',
    fullLift: true,   // the turning half keeps its stack height while it stands
    instruction: 'Turn the model over and around so the legs lie across the middle as one band. Fold the band in half along its length, folding the half on the hind-leg side over onto the half on the head side. Each leg is now half as wide.',
    camera: cam([0.5, -2.0, 2.2], [0, 0.45, 0.05]),
  });
  let lvOpenF = null;
  // Turn over from the end of step 16 into the open position. A turn over followed by a
  // quarter turn is one half turn about a level axis at 45 degrees: find that axis.
  {
    const v0 = 0, P = S16[v0], Q = Topen[v0], c = mul(add(P, Q), 0.5);
    let u = [0, 0, 0];
    S16.forEach((p, v) => { const d = sub(p, P), e = sub(Topen[v], Q); u = add(u, mul(add(d, e), Math.sign(dot(add(d, e), u)) || 1)); });
    u = norm([u[0], u[1], 0]);
    const g = sub(Topen[v0], rotate(P, c, u, Math.PI));     // the slide along the way (step 17 recentred the model)
    const err = Math.max(...S16.map((p, v) => len(sub(add(rotate(p, c, u, Math.PI), g), Topen[v]))));
    console.log(`turn over: axis ${u.map(x => x.toFixed(3))}, slide ${g.map(x => x.toFixed(3))}, fit ${err.toExponential(1)}`);
    if (err > 1e-6) throw new Error(`turn over: the open model is not a half turn of step 16 (${err})`);
    // the open model's layers are step 16's, turned over, so the stack keeps its order all through
    const lo16 = Math.min(...LV16), hi16 = Math.max(...LV16);
    lvOpenF = LV16.map(l => lo16 + hi16 - l);
    // The stack turns as plain layers (no sag): a draped stack carried round rigidly, or blended
    // into another drape, lets thin parts pass through each other while it stands on edge.
    const h16 = LV16.map((l, f) => faces[f].map(() => l)), z16 = (lo16 + hi16) / 2;
    const NF = 12, far = S16.reduce((a, p, v) => (dot(sub(p, c), cross([0, 0, 1], u)) > dot(sub(S16[a], c), cross([0, 0, 1], u)) ? v : a), 0);
    for (let i = 1; i <= NF; i++) {
      const a = Math.PI * i / NF, T = S16.map(p => add(rotate(p, c, u, a), mul(g, i / NF)));
      kfWith(st19, T, local(S16, h16, z16),
        { duration: 1.6 / NF, ...(i > 1 ? { chain: true } : { arrows: [{ from: far, axisPoints: [c.map(round), add(c, u).map(round)], angle: 180 }] }) });
    }
  }
  // it starts from the turned-over model as a flat stack (no motion)
  positionsKF(st19, Topen, { kf: { duration: 0.05, noSettle: true }, levels: lvOpenF });
  const legF = allFaces().filter(f => legFacesOf(V.C_BL)(f) || legFacesOf(V.C_TR)(f));
  const moved = legF.filter(f => faceCentroid(S, f)[0] < -1e-7);
  const legList = vertsOf(moved).filter(v => S[v][0] < -1e-7);
  {
    const pa = [0, 0, 0], pb = [0, 1, 0], angle = valleyAngle(S, legList, pa, pb, 180);
    const T = applyHinge(S, legList, pa, pb, angle * DEG);
    hingeKF(st19, [{ list: legList, pa, pb, angle }], { kf: { duration: 1.6 }, levels: compactLevels(stackFold(T, moved), T) });
    st19.creases = edges.map((_, e) => e).filter(e => edges[e].every(v => Math.abs(S[v][0]) < 1e-7) && edgeFaces[e].some(f => moved.includes(f)) && edgeFaces[e].some(f => legF.includes(f) && !moved.includes(f)))
      .map(e => ({ edge: edges[e], type: 'V' }));
  }
  exposedColors(S, levels, 'legs in half');
  const Tlegs = S, lvLegs = levels.slice(), hL = drape(Tlegs, lvLegs);
  // The closed model with the legs folded: the upper half turned back, its stack reversed on top.
  S0 = Tlegs.map((p, v) => (upV.includes(v) ? Rp(p, 180) : p.slice()));
  { const maxLo = Math.max(...allFaces().filter(f => !isUp[f]).map(f => lvLegs[f])), maxUp = Math.max(...upF.map(f => lvLegs[f]));
    lv0 = seamLevels(compactLevels(allFaces().map(f => (isUp[f] ? maxLo + 1 + maxUp - lvLegs[f] : lvLegs[f])), S0), S0); }
  hS = drape(S0, lv0); zh = Math.max(...hS.flat()) / 2; zmS = meet(hS, []);

  // (20) close while both points turn down inside
  const st20 = step({
    title: 'Reverse fold the trunk and the rear',
    instruction: 'Push the right point down inside along a crease from the back at 45 degrees, and the left point the same way, while you fold the model in half again. The left crease starts close to the middle of the back, so the left point hangs down further than the right: the right one becomes the trunk, the left one the back legs and tail.',
    camera: cam([0.5, -2.3, 2.3], [0, 0.35, 0.1]),
  });
  // Per point: tip pieces of each half, the crease vertex on the back, the end layers.
  const lvEnd = lv0.slice(), tipAll = [];
  for (const pt of PTS) {
    const { C, Ld, P0 } = pt, a3 = [Ld[0], Ld[1], 0];
    const sideOf = p => Math.sign(cross2(Ld, sub2(p, P0)));
    const tipSide = sideOf(S0[C]);
    const pf = allFaces().filter(legFacesOf(C));
    const tip = pf.filter(f => sideOf(faceCentroid(S0, f)) === tipSide), fixed = pf.filter(f => !tip.includes(f));
    const onL = v => Math.abs(cross2(Ld, sub2(S0[v], P0))) < 1e-6;
    // vertices on the point's own spine (the back, beyond the crease) belong to both halves:
    // they stay on the line the tip turns to
    const vU = vertsOf(tip.filter(f => isUp[f])), vL = vertsOf(tip.filter(f => !isUp[f]));
    const spine = vU.filter(v => vL.includes(v) && !onL(v));
    const tipUp = vU.filter(v => !spine.includes(v) && !onL(v));
    const tipLo = vL.filter(v => !spine.includes(v) && !onL(v));
    if (tipUp.some(v => tipLo.includes(v))) throw new Error(`${pt.name}: a tip vertex is in both halves`);
    const Pin = vertsOf(tip).find(v => xyEq(S0[v], P0) && faces.some((fv, f) => isUp[f] && fv.includes(v)) && faces.some((fv, f) => !isUp[f] && fv.includes(v)));
    const Qlo = vertsOf(tip.filter(f => !isUp[f])).find(v => onL(v) && !xyEq(S0[v], P0));
    if (Pin === undefined || Qlo === undefined) throw new Error(`${pt.name}: crease vertices not found`);
    const d0 = norm(sub(S0[C], S0[Pin])), rl = len(sub(S0[C], S0[Pin]));
    // the point goes between the inner layers of the point, each half's stack reversed
    const hi = Math.min(...fixed.filter(f => isUp[f]).map(f => lv0[f])), lo = Math.max(...fixed.filter(f => !isUp[f]).map(f => lv0[f]));
    const tT = tip.filter(f => isUp[f]).sort((a, b) => lv0[a] - lv0[b]), tB = tip.filter(f => !isUp[f]).sort((a, b) => lv0[b] - lv0[a]);
    const dl = (hi - lo) / (tT.length + tB.length + 1);
    tT.forEach((f, k) => { lvEnd[f] = hi - (k + 1) * dl; });
    tB.forEach((f, k) => { lvEnd[f] = lo + (k + 1) * dl; });
    Object.assign(pt, { a3, tip, tipUp, tipLo, spine, Pin, Qlo, d0, rl, c: dot(a3, d0), onL });
    tipAll.push(...tip);
  }
  {
  const st = st20;
  // (2) close while both points turn down inside
  const PHI = [180, 177, 172, 165, 156, 145, 132, 118, 103, 88, 73, 58, 44, 31, 19, 8];
  const phis = PHI.slice(1).flatMap((p, i) => [(p + PHI[i]) / 2, p]).slice(1);
  const stateAt = phi => {
    const T = S0.map((p, v) => (upV.includes(v) ? Rp(p, phi) : p.slice()));
    for (const pt of PTS) {
      const { a3, d0, c, rl, Pin, C } = pt, b3 = Rd(a3, phi), g = dot(a3, b3), ab = cross(a3, b3);
      const x = c / (1 + g), z = Math.sqrt(Math.max(0, 1 - 2 * c * c / (1 + g))) / len(ab);
      const base = mul(add(a3, b3), x), cand = [add(base, mul(ab, z)), sub(base, mul(ab, z))];
      const d = len(sub(cand[0], d0)) >= len(sub(cand[1], d0)) ? cand[0] : cand[1];
      const A4 = angleAbout(a3, d0, d), A1 = angleAbout(b3, Rd(d0, phi), d);
      pt.tipLo.forEach(v => { T[v] = rotate(S0[v], S0[Pin], a3, A4); });
      pt.tipUp.forEach(v => { T[v] = rotate(Rp(S0[v], phi), S0[Pin], b3, A1); });
      pt.spine.forEach(v => { T[v] = add(S0[Pin], mul(d, len(sub(S0[v], S0[Pin])))); });
      pt.dLast = d;
    }
    return T;
  };
  const states = phis.map(stateAt);
  const Tend = clone(S0);
  for (const pt of PTS) {
    [...pt.tipUp, ...pt.tipLo, ...pt.spine].forEach(v => { Tend[v] = reflectIn(S0[v], S0[pt.Pin], pt.a3); });
    const dEnd = norm(sub(Tend[pt.C], S0[pt.Pin]));
    console.log(`${pt.name}: last sampled tip direction is ${(Math.acos(Math.min(1, dot(pt.dLast, dEnd))) / DEG).toFixed(1)} deg from the flat result`);
  }
  const lvFinal = seamLevels(physLevels(states.at(-1), Tend, lvEnd, states.slice(Math.ceil(states.length / 3) - 1)), Tend);
  const hE = drape(Tend, lvFinal, true), zmE = meet(hE, tipAll);
  const arrows = PTS.map(pt => ({ from: pt.C, axis: [pt.Pin, pt.Qlo], angle: upAngle(S0[pt.C], S0[pt.Pin], S0[pt.Qlo], 170) }));
  states.forEach((T, i) => {
    const w = (i + 1) / (states.length + 1), phi = phis[i], open = smooth((phi - 120) / 60);
    const zr = zmE + (zh - zmE) * open;
    // While the points turn, every layer of the body stays on its half's side of the plane
    // the halves meet on (thin parts that sagged across it lie on it), and the turning
    // pieces of the points pass between the halves with no offset.
    const oS = mix(local(S0, apart(hS, zr, 1 - open, []), zr), local(Tlegs, hL, zr), open), oE = local(Tend, apart(hE, zr, 1 - open, tipAll), zr);
    // the turning pieces of the two halves of a point meet between the halves: no offset there
    const k = 1 - smooth(w / 0.1) * smooth((1 - w) / 0.3);
    const o = allFaces().map(f => oS[f].map((x, j) => (x + (oE[f][j] - x) * w) * (tipAll.includes(f) ? k : 1)));
    kfWith(st, T, o, { duration: 2.6 / states.length, ...(i ? { chain: true } : { arrows }) });
  });
  positionsKF(st, Tend, { kf: { duration: 2.6 / states.length, chain: true, center: true }, levels: lvFinal });
  Hheld = drape(S, levels, true);
  // the plane the halves meet on, from here on: thin parts are drawn to it, so it does not drift up
  // when a flap lands on top
  { const hh = Hheld.flat(), lo = Math.min(...levels); CENTER = (Math.max(...hh) + Math.min(...hh)) / 2 - lo; Hheld = drape(S, levels, CENTER); }
  console.log(`reverse folds: draped ${Math.max(...hS.flat()).toFixed(1)} -> ${Math.max(...hE.flat()).toFixed(1)} layers, halves meet at ${zmS.toFixed(1)} / ${zmE.toFixed(1)}, open hinge ${zh.toFixed(1)}`);
  st.creases = PTS.flatMap(pt => edges.map((_, e) => e)
    .filter(e => pt.onL(edges[e][0]) && pt.onL(edges[e][1]) && edgeFaces[e].some(f => pt.tip.includes(f)))
    .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => isUp[f]) ? 'M' : 'V' })));
  exposedColors(S, levels, 'head and hind leg');

  // (21) fold the rear over: everything behind the rear point's back edge (the point and the
  // corner of the body behind it), all layers together, folds forward along that vertical line
  // only the half facing you: the rear point then opens into a kite about its back edge
  const nearUp = levels.reduce((b, l, f) => (l > levels[b] ? f : b), 0), nearIsUp = isUp[nearUp];
  const near = f => isUp[f] === nearIsUp;
  requireCut('REAR', { faces: f => near(f) && faces[f].some(v => S[v][0] < HIND_X - 1e-7) && faces[f].some(v => S[v][0] > HIND_X + 1e-7), line: { p: [HIND_X, 0], d: [0, 1] } });
  const st21 = step({
    title: 'Open the rear into a kite',
    fullLift: true,
    instruction: 'Fold the front half of the back point, with the corner of the body behind it, over to the right along the point\'s vertical back edge. The back point opens into a kite, its two halves either side of that edge.',
    camera: cam([-0.3, -1.4, 1.8], [-0.2, 0.3, 0.0]),
  });
  {
    const nearV = new Set(vertsOf(allFaces().filter(near))), farV = new Set(vertsOf(allFaces().filter(f => !near(f))));
    const list = S.map((p, v) => v).filter(v => S[v][0] < HIND_X - 1e-7 && nearV.has(v)), pa = [HIND_X, 0, 0], pb = [HIND_X, 1, 0];
    if (list.some(v => farV.has(v))) throw new Error('rear: a moving vertex is also in the far half');
    const angle = valleyAngle(S, list, pa, pb, 180), T = applyHinge(S, list, pa, pb, angle * DEG), moved = facesOf(list);
    { const T0 = S; hingeKF(st21, [{ list, pa, pb, angle }], { kf: { duration: 1.6, center: true }, levels: compactLevels(stackFold(T, moved), T) }); heldAfterFreeze(T0, () => false); }
    st21.creases = edges.map((_, e) => e).filter(e => edges[e].every(v => Math.abs(S[v][0] - HIND_X) < 1e-7) && edgeFaces[e].some(f => moved.includes(f))).map(e => ({ edge: edges[e], type: 'V' }));
    exposedColors(S, levels, 'rear kite');

    // (22) on the kite: the tip up to the front feet's height, then each side in so that its
    // edge meets the centre line (with the body corner behind it)
    const kiteV = vertsOf(moved), Qv = kiteV.reduce((a, v) => (S[v][0] > S[a][0] ? v : a));
    const Y = Math.min(...allFaces().filter(f => legFacesOf(V.C_BL)(f) || legFacesOf(V.C_TR)(f)).flatMap(f => faces[f].map(v => S[v][1])));
    const yTip = S[V.C_TL][1], yQ = S[Qv][1], wQ = S[Qv][0] - HIND_X;
    const hw = wQ / 2, XLf = HIND_X - hw, XRf = HIND_X + hw;                     // the sides meet on the centre line
    console.log(`kite: folded tip ${(wQ * (Y - yTip) / (yQ - yTip)).toFixed(3)} each side of the centre at its fold, sides fold at ${hw.toFixed(3)}; tip ${(Y - yTip).toFixed(3)} long`);
    const mv19 = new Set(moved);
    requireCut('KITETIP', { faces: f => faceCentroid(S, f)[0] < 0 && faces[f].some(v => S[v][1] < Y - 1e-7) && faces[f].some(v => S[v][1] > Y + 1e-7), line: { p: [0, Y], d: [1, 0] } });
    requireCut('KITEL', { faces: f => !near(f) && faces[f].some(v => S[v][0] < XLf - 1e-7) && faces[f].some(v => S[v][0] > XLf + 1e-7), line: { p: [XLf, 0], d: [0, 1] } });
    requireCut('KITER', { faces: f => mv19.has(f) && faces[f].some(v => S[v][0] < XRf - 1e-7) && faces[f].some(v => S[v][0] > XRf + 1e-7), line: { p: [XRf, 0], d: [0, 1] } });
    const st22 = step({
      title: 'Fold the sides in and the tip up',
      fullLift: true,
      instruction: 'Fold the left side of the kite in so that its edge meets the centre line, and the right side the same way. The corners of the body behind the sides go with them. Then fold the tip up, over the sides, level with the front feet.',
      camera: cam([-0.3, -1.2, 1.9], [-0.3, 0.25, 0.0]),
    });
    const fold = (list, pa, pb, dur, compact = true) => {
      const angle = valleyAngle(S, list, pa, pb, 180), T = applyHinge(S, list, pa, pb, angle * DEG), mv = facesOf(list);
      const T0 = S;
      hingeKF(st22, [{ list, pa, pb, angle }], { kf: { duration: dur, center: true }, levels: compact ? compactLevels(stackFold(T, mv), T) : stackFold(T, mv) });
      heldAfterFreeze(T0, () => false);
      return mv;
    };
    const kiteF = allFaces().filter(f => faceCentroid(S, f)[0] < 0);
    const tipList = vertsOf(kiteF).filter(v => S[v][1] < Y - 1e-7);
    const farV2 = new Set(vertsOf(allFaces().filter(f => !near(f)))), nearOnly = new Set(vertsOf(allFaces().filter(near)));
    const leftList = [...farV2].filter(v => S[v][0] < XLf - 1e-7);
    if (leftList.some(v => nearOnly.has(v))) throw new Error('kite: a left-side vertex is in the near half');
    fold(leftList, [XLf, 0, 0], [XLf, 1, 0], 1.2);
    const rightList = vertsOf([...mv19]).filter(v => S[v][0] > XRf + 1e-7);
    fold(rightList, [XRf, 0, 0], [XRf, 1, 0], 1.2, false);   // its hinge is right by the body's centre fold: keep the folding layers on top all the way
    // the tip last, over the folded sides, so it lies on top and can turn out between the halves later
    const tipList2 = vertsOf(allFaces().filter(f => faceCentroid(S, f)[0] < 0)).filter(v => S[v][1] < Y - 1e-7);
    const tipMv = fold(tipList2, [0, Y, 0], [1, Y, 0], 1.2);
    exposedColors(S, levels, 'kite tip and sides');

    // (23) pull the tip out as a tail. The tip lies on the kite pointing up; once the rear is
    // closed it is a point between the two halves, and pulling it out is an inside reverse fold
    // on a crease at 45 degrees from its spine. With rigid paper that turn only happens while
    // the rear closes (as the reverse folds of step 18), so both go together: each half of the
    // tail turns about its own crease line while the near half swings back over.
    const TAIL_D = 0.285 * (Y - yTip);  // crease vertex above the tip's fold: the same share of the tip as in the photo
    const P = [HIND_X, Y + TAIL_D], dF = [-1 / R2, 1 / R2], dN = [1 / R2, 1 / R2];
    const across = (f, d) => { const s = faces[f].map(v => cross2(d, sub2(S[v], P))); return s.some(x => x > 1e-7) && s.some(x => x < -1e-7); };
    requireCut('TAILF', { faces: f => tipMv.includes(f) && !near(f) && across(f, dF), line: { p: P, d: dF } });
    requireCut('TAILN', { faces: f => tipMv.includes(f) && near(f) && across(f, dN), line: { p: P, d: dN } });
    const st23 = step({
      title: 'Close the rear and pull out the tail',
      instruction: 'Fold the front half of the rear back over onto the back half. As it closes, pull the tip out from between the halves along a crease at 45 degrees, so it sticks out behind as a short tail.',
      camera: cam([-0.5, -1.4, 1.9], [-0.3, 0.25, 0.0]),
    });
    const axP = [HIND_X, 0, 0], axK = [0, 1, 0];
    let sgn = 1;
    const Rp = (p, phi) => rotate(p, axP, axK, sgn * angle * DEG * phi / 180);   // the near half, opened by phi
    const Rd = (d, phi) => rotate(d, [0, 0, 0], axK, sgn * angle * DEG * phi / 180);
    const inList = new Set(list);
    const S0c = S.map((p, v) => (inList.has(v) ? rotate(p, axP, axK, -angle * DEG) : p.slice()));
    if (Math.max(...list.map(v => len(sub(Rp(S0c[v], 180), S[v])))) > 1e-9) throw new Error('tail: the closed rear does not reopen to the kite');
    if (Math.max(...list.map(v => Rp(S0c[v], 90)[2])) < 1e-6) sgn = -1;        // the near half swings over the top
    const movedC = allFaces().filter(f => faces[f].some(v => inList.has(v)));
    const movedSet = new Set(movedC);
    // closed layers: the near half back on top, its stack reversed
    const maxLo = Math.max(...allFaces().filter(f => !movedSet.has(f)).map(f => levels[f])), maxUp = Math.max(...movedC.map(f => levels[f]));
    const lv0c = allFaces().map(f => (movedSet.has(f) ? maxLo + 1 + maxUp - levels[f] : levels[f]));
    // the tail: the tip beyond the crease, both halves
    const a3 = [dF[0], dF[1], 0];
    const sideOf = p => Math.sign(cross2(dF, sub2(p, P)));
    const onL = v => Math.abs(cross2(dF, sub2(S0c[v], P))) < 1e-6;
    const tipV = vertsOf(tipMv), Ct = tipV.reduce((a, v) => (S0c[v][1] > S0c[a][1] ? v : a));
    const tailSide = sideOf(S0c[Ct]);
    const tail = tipMv.filter(f => sideOf(faceCentroid(S0c, f)) === tailSide);
    const tailSet = new Set(tail);
    const vU = vertsOf(tail.filter(f => movedSet.has(f))), vL = vertsOf(tail.filter(f => !movedSet.has(f)));
    const spine = vU.filter(v => vL.includes(v) && !onL(v));
    const tipUp = vU.filter(v => !spine.includes(v) && !onL(v)), tipLo = vL.filter(v => !spine.includes(v) && !onL(v));
    if (tipUp.some(v => tipLo.includes(v))) throw new Error('tail: a vertex is in both halves');
    const Pin = vertsOf(tail).find(v => xyEq(S0c[v], P) && vU.includes(v) && vL.includes(v));
    const Qlo = vL.find(v => onL(v) && !xyEq(S0c[v], P));
    if (Pin === undefined || Qlo === undefined) throw new Error('tail: crease vertices not found');
    const d0 = norm(sub(S0c[Ct], S0c[Pin])), c = dot(a3, d0);
    console.log(`tail: ${tail.length} faces (${vU.length}/${vL.length} vertices per half, ${spine.length} on the spine)`);
    // closed levels: the tail goes between the halves, each half's stack reversed
    const inRear = f => faceCentroid(S0c, f)[0] < HIND_X + 1e-7;
    const hi = Math.min(...movedC.filter(f => !tailSet.has(f) && inRear(f)).map(f => lv0c[f]));
    const lo = Math.max(...allFaces().filter(f => !movedSet.has(f) && !tailSet.has(f) && inRear(f)).map(f => lv0c[f]));
    const lvEnd = lv0c.slice();
    const tT = tail.filter(f => movedSet.has(f)).sort((a, b) => lv0c[a] - lv0c[b]), tB = tail.filter(f => !movedSet.has(f)).sort((a, b) => lv0c[b] - lv0c[a]);
    const dl = (hi - lo) / (tT.length + tB.length + 1);
    tT.forEach((f, k) => { lvEnd[f] = hi - (k + 1) * dl; });
    tB.forEach((f, k) => { lvEnd[f] = lo + (k + 1) * dl; });
    const stateAt = phi => {
      const T = S0c.map((p, v) => (inList.has(v) ? Rp(p, phi) : p.slice()));
      const b3 = Rd(a3, phi), g = dot(a3, b3), ab = cross(a3, b3);
      if (len(ab) < 1e-9) return T;
      const x = c / (1 + g), z = Math.sqrt(Math.max(0, 1 - 2 * c * c / (1 + g))) / len(ab);
      const base = mul(add(a3, b3), x), cand = [add(base, mul(ab, z)), sub(base, mul(ab, z))];
      const d = cand[0][2] >= cand[1][2] ? cand[0] : cand[1];      // the tail turns out between the halves
      const A4 = angleAbout(a3, d0, d), A1 = angleAbout(b3, Rd(d0, phi), d);
      tipLo.forEach(v => { T[v] = rotate(S0c[v], S0c[Pin], a3, A4); });
      tipUp.forEach(v => { T[v] = rotate(Rp(S0c[v], phi), S0c[Pin], b3, A1); });
      spine.forEach(v => { T[v] = add(S0c[Pin], mul(d, len(sub(S0c[v], S0c[Pin])))); });
      return T;
    };
    const PHI = [180, 177, 172, 165, 156, 145, 132, 118, 103, 88, 73, 58, 44, 31, 19, 8];
    const phis = PHI.slice(1).flatMap((p, i) => [(p + PHI[i]) / 2, p]).slice(1);
    const states = phis.map(stateAt);
    const Tend = clone(S0c);
    [...tipUp, ...tipLo, ...spine].forEach(v => { Tend[v] = reflectIn(S0c[v], S0c[Pin], a3); });
    const lvFinal = compactLevels(physLevels(states.at(-1), Tend, lvEnd, states.slice(Math.ceil(states.length / 3) - 1)), Tend);
    const arrow = { from: Ct, axis: [Pin, Qlo], angle: upAngle(S[Ct], S[Pin], S[Qlo], 170) };
    // Layer offsets along each face's own normal, blended from the open stack to the closed
    // one: a rigid half keeps the sign of its offset all the way round, so the standing half
    // stays clear of the other near the hinge. Closed, the three groups (paper that stays, the
    // tail, the half that swings back) are stacked apart, each group compacted on its own.
    const groupCompact = fs => { const order = fs.slice().sort((f, g) => lvFinal[f] - lvFinal[g]), out = new Map();
      order.forEach((f, i) => { let m = -1; for (let j = 0; j < i; j++) { const g = order[j]; if (round(lvFinal[g]) < round(lvFinal[f]) && out.get(g) > m && overlap(Tend, f, g)) m = out.get(g); } out.set(f, m + 1); });
      return out; };
    const statF = allFaces().filter(f => !movedSet.has(f) && !tailSet.has(f)), movF = movedC.filter(f => !tailSet.has(f));
    const cS = groupCompact(statF), cT = groupCompact(tail), cM = groupCompact(movF);
    const mS = Math.max(...cS.values()), mT = Math.max(...cT.values());
    const LG = allFaces().map(f => (cS.has(f) ? cS.get(f) : cT.has(f) ? mS + 1 + cT.get(f) : mS + mT + 2 + cM.get(f)));
    // Heights: the body that stays put keeps exactly the heights it rests at before the step; the
    // rear and the tail start from theirs and end draped on it. All offsets are measured from one
    // plane, the middle of the hinge, so the turning half pivots about its own crease instead of
    // first rising off the table as a block.
    const stat = new Set(statF);
    const hS = Hheld, lvClosed = seamLevels(compactLevels(LG, Tend), Tend);
    // the rear is a thin part of the model: closed, its layers centre on the plane the halves meet
    // on, as the tail and the legs do. Only the paper the closing rear does not land on stays put.
    const landed = statF.filter(f => [...movF, ...tail].some(g => overlap(Tend, f, g)));
    const keepF = statF.filter(f => !landed.includes(f));
    const hE = drape(Tend, lvClosed, CENTER, new Map(keepF.map(f => [f, hS[f]])));
    // while it turns the rear closes onto the paper it lands on as that lies; only as it comes
    // down flat does the closed rear settle onto the middle plane
    const hE0 = drape(Tend, lvClosed, CENTER, new Map(statF.map(f => [f, hS[f]])));
    const onHinge = v => Math.abs(cross2(sub2(S0c[Qlo], S0c[Pin]), sub2(S0c[v], S0c[Pin]))) < 1e-7;
    const hingeH = movF.flatMap(f => faces[f].map((v, j) => (onHinge(v) ? hS[f][j] : null)).filter(x => x !== null));
    const Z = (Math.min(...hingeH) + Math.max(...hingeH)) / 2;
    const oO = local(S, hS, Z), oC = local(Tend, hE, Z);
    const oC0 = local(Tend, hE0, Z);
    states.forEach((T, i) => {
      const w = smooth((i + 1) / (states.length + 1));
      const k = 1 - smooth(w / 0.3) * smooth((1 - w) / 0.3);      // the turning tail passes between the halves with no offset
      const m = smooth((w - 0.6) / 0.4);
      const o = allFaces().map(f => oO[f].map((x, j) => (x + (oC0[f][j] - x) * w) * (tailSet.has(f) ? k : 1) + (oC[f][j] - oC0[f][j]) * m));
      kfWith(st23, T, o, { duration: 2.6 / states.length, ...(i ? { chain: true } : { arrows: [arrow] }) });
    });
    // the body that stays put keeps its heights through the step and in the closed pose
    positionsKF(st23, Tend, { kf: { duration: 2.6 / states.length, chain: true, center: true, freeze: keepF }, levels: compactLevels(LG, Tend) });
    heldAfterFreeze(S0c, f => keepF.includes(f));
    st23.creases = edges.map((_, e) => e).filter(e => edges[e].every(v => xyEq(S0c[v], P) || onL(v)) && edgeFaces[e].some(f => tailSet.has(f)))
      .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => movedSet.has(f)) ? 'M' : 'V' }));
    exposedColors(S, levels, 'tail');

    // (24)-(25) the trunk and the nose: two reverse folds of the trunk (the head point), at 45
    // degrees from its back edge. As with the tail, rigid paper can only turn a reverse fold
    // while the point's halves close: the head opens flat (24), then closes while the trunk
    // bends forward and its end turns down again as the nose (25).
    {
      const HX = HEAD_X, Ct = V.C_BR;
      const run = Y - S[Ct][1];                             // the nose ends at the floor (front feet)
      // the nose: half as long as it would be ending at the floor
      const NOSE = 0.5, p2y = S[Ct][1] + NOSE * (TRUNK_Y - run - S[Ct][1]);
      const P1 = [HX, TRUNK_Y], P2 = [HX, p2y], dT = [1 / R2, -1 / R2];
      // the nose crease: at 22.5 degrees to the trunk, so the nose turns 45 degrees down from the
      // trunk (which the first crease turns to point straight forward)
      const dN = [Math.cos(67.5 * DEG), -Math.sin(67.5 * DEG)];
      if (!(P2[1] > S[Ct][1] + 0.02)) throw new Error('trunk: the nose bend is below the trunk tip');
      const crossLine = (f, P, d) => { const q = faces[f].map(v => cross2(d, sub2(S[v], P))); return q.some(x => x > 1e-7) && q.some(x => x < -1e-7); };
      const trunkFace = f => legFacesOf(Ct)(f) && faces[f].every(v => S[v][0] > HX - 1e-7);
      requireCut('TRUNK1', { faces: f => trunkFace(f) && crossLine(f, P1, dT), line: { p: P1, d: dT } });
      requireCut('TRUNK2', { faces: f => trunkFace(f) && crossLine(f, P2, dN), line: { p: P2, d: dN } });
      requireCut('HEADOPEN', { faces: f => near(f) && crossLine(f, [HX, 0], [0, 1]), line: { p: [HX, 0], d: [0, 1] } });
      // (24) open the head: the front half of the trunk and the head corner behind it fold over
      const st24 = step({
        title: 'Open the head',
        fullLift: true,
        instruction: 'Fold the front half of the trunk, with the corner of the head behind it, over to the left along the trunk\'s back edge. The trunk opens flat, its two halves either side of that edge.',
        camera: cam([0.5, -1.4, 1.9], [0.3, 0.25, 0.0]),
      });
      const nearV = new Set(vertsOf(allFaces().filter(near))), farV = new Set(vertsOf(allFaces().filter(f => !near(f))));
      const hl = S.map((p, v) => v).filter(v => S[v][0] > HX + 1e-7 && nearV.has(v));
      if (hl.some(v => farV.has(v))) throw new Error('head: a moving vertex is also in the far half');
      const pa = [HX, 0, 0], pb = [HX, 1, 0], axK = [0, 1, 0];
      const ang = valleyAngle(S, hl, pa, pb, 180), mvH = facesOf(hl);
      const Sc = S, lvC = levels.slice();
      const Topen = applyHinge(S, hl, pa, pb, ang * DEG);
      // the body behind the head keeps its heights while the head opens (the far half of the trunk,
      // joined to the opening half, is left free to meet it)
      const keepF = allFaces().filter(f => faceCentroid(S, f)[0] < HX);
      hingeKF(st24, [{ list: hl, pa, pb, angle: ang }], { kf: { duration: 1.6, center: true, freeze: keepF }, levels: compactLevels(stackFold(Topen, mvH), Topen) });
      heldAfterFreeze(Sc, f => keepF.includes(f));
      st24.creases = edges.map((_, e) => e).filter(e => edges[e].every(v => Math.abs(S[v][0] - HX) < 1e-7) && edgeFaces[e].some(f => mvH.includes(f))).map(e => ({ edge: edges[e], type: 'V' }));
      exposedColors(S, levels, 'head opened');
      const lvO = levels.slice();

      // (25) close while the trunk bends forward and the nose turns down
      const st25 = step({
        title: 'Reverse fold the trunk and the nose',
        instruction: 'Fold the front half of the head back over onto the back half. As it closes, push the trunk inside along a crease at 45 degrees so it points forward, and push its end inside again along a shallower crease so the nose points forward and 45 degrees down.',
        camera: cam([0.7, -1.4, 1.9], [0.35, 0.2, 0.0]),
      });
      const inL = new Set(hl), mvSet = new Set(mvH);
      let sgn = 1;
      const Rp = (p, phi) => rotate(p, pa, axK, sgn * ang * DEG * phi / 180);
      const Rd = (d, phi) => rotate(d, [0, 0, 0], axK, sgn * ang * DEG * phi / 180);
      if (Math.max(...hl.map(v => len(sub(Rp(Sc[v], 180), Topen[v])))) > 1e-9) throw new Error('trunk: the closed head does not reopen');
      if (Math.max(...hl.map(v => Rp(Sc[v], 90)[2])) < 1e-6) sgn = -1;
      const a3 = [dT[0], dT[1], 0], a3n = [dN[0], dN[1], 0], d0 = [0, -1, 0];
      const Q1 = [P1[0], P1[1], 0], Q2 = [P2[0], P2[1], 0];
      const side = (p, P, d = dT) => Math.sign(cross2(d, sub2(p, P)));
      const tip1 = side(Sc[Ct], P1), tip2 = side(Sc[Ct], P2, dN);
      const onL = (v, P, d = P === P2 ? dN : dT) => Math.abs(cross2(d, sub2(Sc[v], P))) < 1e-6;
      const tF = allFaces().filter(f => legFacesOf(Ct)(f) && faces[f].every(v => Sc[v][0] > HX - 1e-7));
      const C = tF.filter(f => side(faceCentroid(Sc, f), P2, dN) === tip2), B = tF.filter(f => side(faceCentroid(Sc, f), P1) === tip1 && !C.includes(f));
      const bSet = new Set(B), cSet = new Set(C), inner = new Set([...B, ...C]);
      const split = (fs, P) => {
        const vN = vertsOf(fs.filter(f => mvSet.has(f))), vF = vertsOf(fs.filter(f => !mvSet.has(f)));
        const sp = vN.filter(v => vF.includes(v) && !onL(v, P));
        return { sp, nr: vN.filter(v => !sp.includes(v) && !onL(v, P)), fr: vF.filter(v => !sp.includes(v) && !onL(v, P)) };
      };
      const vb = split(B, P1), vcAll = split(C, P2);
      const inC = new Set([...vcAll.sp, ...vcAll.nr, ...vcAll.fr]);
      ['sp', 'nr', 'fr'].forEach(k => { vb[k] = vb[k].filter(v => !inC.has(v)); });
      if (vb.nr.some(v => vb.fr.includes(v)) || vcAll.nr.some(v => vcAll.fr.includes(v))) throw new Error('trunk: a vertex is in both halves');
      console.log(`trunk: ${B.length} faces in the trunk bend, ${C.length} in the nose; spine ${vb.sp.length}/${vcAll.sp.length}`);
      const solve = (b3, prefer, A = a3) => {
        const c = dot(A, d0), g = dot(A, b3), ab = cross(A, b3);
        if (len(ab) < 1e-9) return null;
        const x = c / (1 + g), z = Math.sqrt(Math.max(0, 1 - 2 * c * c / (1 + g))) / len(ab);
        const base = mul(add(A, b3), x), cand = [add(base, mul(ab, z)), sub(base, mul(ab, z))];
        return dot(cand[0], prefer) >= dot(cand[1], prefer) ? cand[0] : cand[1];
      };
      const stateAt = phi => {
        const T = Sc.map((p, v) => (inL.has(v) ? Rp(p, phi) : p.slice()));
        const b3 = Rd(a3, phi), d1 = solve(b3, [0, 0, 1]);           // the bend turns out between the halves
        if (!d1) return T;
        const A4 = angleAbout(a3, d0, d1), A1 = angleAbout(b3, Rd(d0, phi), d1);
        const F1 = p => rotate(p, Q1, a3, A4), N1 = p => rotate(Rp(p, phi), Q1, b3, A1);
        vb.fr.forEach(v => { T[v] = F1(Sc[v]); });
        vb.nr.forEach(v => { T[v] = N1(Sc[v]); });
        vb.sp.forEach(v => { T[v] = add(Q1, mul(d1, len(sub(Sc[v], Q1)))); });
        // the nose: the same turn inside the bent part, whose halves (seen from its far half)
        // close about the spine by M
        const Md = d => rotate(rotate(Rd(d, phi), [0, 0, 0], b3, A1), [0, 0, 0], a3, -A4);
        const M = p => rotate(N1(p), Q1, a3, -A4);
        const b3n = Md(a3n), probe = Md([1, 0, 0]);
        const d2 = solve(b3n, [0, 0, Math.sign(probe[2]) || 1], a3n);
        if (!d2) {
          vcAll.fr.forEach(v => { T[v] = F1(Sc[v]); }); vcAll.nr.forEach(v => { T[v] = N1(Sc[v]); });
          vcAll.sp.forEach(v => { T[v] = F1(Sc[v]); });
          return T;
        }
        const A4n = angleAbout(a3n, d0, d2), A1n = angleAbout(b3n, Md(d0), d2);
        vcAll.fr.forEach(v => { T[v] = F1(rotate(Sc[v], Q2, a3n, A4n)); });
        vcAll.nr.forEach(v => { T[v] = F1(rotate(M(Sc[v]), Q2, b3n, A1n)); });
        vcAll.sp.forEach(v => { T[v] = F1(add(Q2, mul(d2, len(sub(Sc[v], Q2))))); });
        return T;
      };
      const PHI = [180, 177, 172, 165, 156, 145, 132, 118, 103, 88, 73, 58, 44, 31, 19, 8];
      const phis = PHI.slice(1).flatMap((p, i) => [(p + PHI[i]) / 2, p]).slice(1);
      const states = phis.map(stateAt);
      const Tend = clone(Sc);
      [...vb.sp, ...vb.nr, ...vb.fr].forEach(v => { Tend[v] = reflectIn(Sc[v], Q1, a3); });
      [...vcAll.sp, ...vcAll.nr, ...vcAll.fr].forEach(v => { Tend[v] = reflectIn(reflectIn(Sc[v], Q2, a3n), Q1, a3); });
      const gapEnd = Math.max(...S.map((_, v) => len(sub(states.at(-1)[v], Tend[v]))));
      console.log(`trunk: last sampled state is ${gapEnd.toFixed(3)} from the flat result`);
      // layers: the bent part between the trunk's halves, the nose between the bent part's
      const mxL = Math.max(...lvC);
      const lvEnd = allFaces().map(f => (inner.has(f)
        ? (mvSet.has(f) ? (cSet.has(f) ? 3000 + lvC[f] : 4000 + mxL - lvC[f]) : (cSet.has(f) ? 2000 + lvC[f] : 1000 + mxL - lvC[f]))
        : (mvSet.has(f) ? 5000 + lvC[f] : lvC[f])));
      const lvPhys = physLevels(states.at(-1), Tend, lvEnd, states.slice(Math.ceil(states.length / 3) - 1));
      const gc = fs => { const order = fs.slice().sort((f, g) => lvPhys[f] - lvPhys[g]), out = new Map();
        order.forEach((f, i) => { let m = -1; for (let j = 0; j < i; j++) { const g = order[j]; if (round(lvPhys[g]) < round(lvPhys[f]) && out.get(g) > m && overlap(Tend, f, g)) m = out.get(g); } out.set(f, m + 1); });
        return out; };
      const statF = allFaces().filter(f => !mvSet.has(f) && !inner.has(f)), movF = mvH.filter(f => !inner.has(f));
      const cS = gc(statF), cI = gc([...inner]), cM = gc(movF);
      const mS = Math.max(...cS.values()), mI = Math.max(...cI.values());
      const LG = allFaces().map(f => (cS.has(f) ? cS.get(f) : cI.has(f) ? mS + 1 + cI.get(f) : mS + mI + 2 + cM.get(f)));
      // Heights: the layers that stay put keep exactly the heights they rest at before the step,
      // all through it and after; the trunk and the head that move rest on them at the end,
      // each one layer above whatever lies under it there.
      const hS = Hheld;
      const hE = drape(Tend, LG, CENTER, new Map(statF.map(f => [f, hS[f]])));
      // the plane the head turns about: the middle of the trunk's layers once closed
      const innerH = [...inner].flatMap(f => hE[f]);
      const Z = (Math.min(...innerH) + Math.max(...innerH)) / 2;
      const oO = local(Topen, hS, Z), oC = local(Tend, hE, Z);
      const Q1v = vertsOf(B).find(v => onL(v, P1) && !mvSet.has(faces.findIndex(fv => fv.includes(v)))) ?? vertsOf(B).find(v => onL(v, P1));
      const arrow = { from: Ct, axis: [vertsOf(B).find(v => xyEq(Sc[v], P1)), Q1v], angle: 170 };
      const sq = Math.min(1, 1 / Math.max(...[...inner].flatMap(f => oC[f].map(Math.abs))));
      const stat = new Set(statF);
      // a moving face joined to the trunk is the same sheet at the crease: once the two have lifted
      // apart, its corners there follow the trunk's squeezed corner, or the crease splits and the two
      // cross near it
      const joinAt = new Map();
      allFaces().filter(f => !inner.has(f) && !stat.has(f)).forEach(f => faces[f].forEach((v, j) => {
        const cand = [...inner].filter(g => faces[g].includes(v));
        if (!cand.length) return;
        const edgeMate = cand.find(g => faces[f].filter(u => faces[g].includes(u)).length >= 2);
        if (!edgeMate) return;
        const g = edgeMate ?? cand[0];
        joinAt.set(`${f}:${j}`, [g, faces[g].indexOf(v)]);
      }));
      states.forEach((T, i) => {
        const w = smooth((i + 1) / (states.length + 1));
        // the bend and the nose fold against each other along their creases: offsets that differ
        // between them would split those creases, so while they turn the trunk's layers keep their
        // closed order squeezed to within a layer of each other, and spread out only as it closes
        const kO = i === 0 ? 1 : 0, kC = smooth((w - 0.8) / 0.2);
        const o = allFaces().map(f => (stat.has(f) ? oO[f]
          : inner.has(f) ? oO[f].map((x, j) => (kO ? x : oC[f][j] * (sq + (1 - sq) * kC)))
          : oO[f].map((x, j) => { const lin = x + (oC[f][j] - x) * w, jm = joinAt.get(`${f}:${j}`);
            if (!jm || kO) return lin; const [g, jg] = jm;
            const tgt = oC[g][jg] * (sq + (1 - sq) * kC) + (oC[f][j] - oC[g][jg]) * kC;
            const m = smooth((w - 0.2) / 0.4); return lin + (tgt - lin) * m; })));
        kfWith(st25, T, o, { duration: 3.0 / states.length, ...(i ? { chain: true } : { arrows: [arrow] }) });
      });
      kfWith(st25, Tend, oC, { duration: 3.0 / states.length, chain: true });
      st25.creases = edges.map((_, e) => e).filter(e => edges[e].every(v => onL(v, P1)) || edges[e].every(v => onL(v, P2)))
        .filter(e => edgeFaces[e].some(f => inner.has(f)))
        .map(e => ({ edge: edges[e], type: edgeFaces[e].some(f => mvSet.has(f)) ? 'M' : 'V' }));
      exposedColors(S, levels, 'trunk and nose');

      // (26) stand it up: the whole model turns a quarter turn about its length onto its feet.
      // A rigid turn: each corner keeps its offset along its face's normal. It stops just short
      // of upright (STAND deg) so every face keeps a definite up side.
      const STAND = 88, base = S, xs = base.map(p => p[0]), ys = base.map(p => p[1]), zs = base.map(p => p[2]);
      const ctr = [(Math.min(...xs) + Math.max(...xs)) / 2, (Math.min(...ys) + Math.max(...ys)) / 2, (Math.min(...zs) + Math.max(...zs)) / 2];
      const st26 = step({
        title: 'Stand it up',
        instruction: 'Stand the elephant on its feet, the trunk hanging down in front and the tail behind.',
        camera: cam([0.25, -2.1, 0.75], [0.1, 0.0, 0.25]),
      });
      const NS = 12;
      for (let i = 1; i <= NS; i++) {
        const th = STAND * DEG * smooth(i / NS);
        const T = base.map(p => rotate(p, ctr, [1, 0, 0], th));
        kfWith(st26, T, oC, { duration: 2.0 / NS, ...(i > 1 ? { chain: true } : {}) });
      }
    }
  }
  }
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
  // (the edge of that fold that starts at O: later cuts can split O-X_TR)
  const eRef = edges.findIndex(([p, q]) => { if (p !== V.O && q !== V.O) return false;
    const u = sub2(coords[p === V.O ? q : p], coords[V.O]), w = sub2(coords[V.X_TR], coords[V.O]);
    return Math.abs(cross2(u, w)) < 1e-9 && u[0] * w[0] + u[1] * w[1] > 0; });
  if (eRef < 0) throw new Error('reference edge O-X_TR not found');
  const ref = sgn(allStates[1], eRef);
  allStates.forEach(T => edges.forEach((_, e) => {
    if (assign[e] !== 'F' || flexEdges.has(e)) return;     // flex lines stay F (no crease)
    const s = sgn(T, e);
    if (s) assign[e] = s === ref ? 'V' : 'M';
  }));
}

settleCorners(SETTLE, faces, edges, edgeFaces, new Set(), faceNormal, renderPieces(faces, []), new Map());
return { steps, assign };
} // main

/* ---------------- run (restarting whenever a step refines the crease pattern) ---------------- */
let run;
/* ---------------- corner levels (from the spider; see settleCorners there) ----------------
   Each flat keyframe from SETTLE_FROM on: per-corner levels so a face tilts (at most
   MAX_TILT) to rest on what is under it, overlapping faces at least one level apart. */
function renderPieces(faces, splits) {
  const split = new Map(splits.map(([f, i, t, j, u]) => [f, { i, t, j, u }]));
  return faces.map((fv, f) => {
    const n = fv.length, sp = split.get(f);
    if (!sp) return { extra: [], polys: [fv.map((_, k) => k)] };
    const a = [n], b = [n + 1];
    for (let k = (sp.i + 1) % n; ; k = (k + 1) % n) { a.push(k); if (k === sp.j) break; }
    a.push(n + 1);
    for (let k = (sp.j + 1) % n; ; k = (k + 1) % n) { b.push(k); if (k === sp.i) break; }
    b.push(n);
    return { extra: [[sp.i, sp.t], [sp.j, sp.u]], polys: [a, b] };
  });
}
function settleCorners(recs, faces, edges, edgeFaces, rampFaces, faceNormal, pieces, rampPiece) {
  const nF = faces.length;
  const off = []; let nC = 0;
  faces.forEach((fv, f) => { off.push(nC); nC += fv.length + pieces[f].extra.length; });
  const at = (f, v) => off[f] + faces[f].indexOf(v);
  // A face's level at parameter u along edge e (from edges[e][0]), from its corners there.
  const edgeExpr = (f, e, u) => {
    const fv = faces[f], [a, b] = edges[e], pts = [[0, at(f, a)], [1, at(f, b)]];
    pieces[f].extra.forEach(([i, t], k) => {
      const p = fv[i], q = fv[(i + 1) % fv.length];
      if (p === a && q === b) pts.push([t, off[f] + fv.length + k]); else if (p === b && q === a) pts.push([1 - t, off[f] + fv.length + k]);
    });
    pts.sort((x, y) => x[0] - y[0]);
    for (let k = 0; k < pts.length - 1; k++) if (u <= pts[k + 1][0] + 1e-9) {
      const w = (u - pts[k][0]) / (pts[k + 1][0] - pts[k][0]);
      return [[pts[k][1], 1 - w], [pts[k + 1][1], w]];
    }
  };
  // Pairs of level expressions to bring together: the two faces of each crease, at its
  // ends and wherever either face is split along it.
  const ties = [];
  edges.forEach((ed, e) => {
    const fl = edgeFaces[e]; if (fl.length !== 2) return;
    const us = new Set([0, 1]);
    for (const f of fl) pieces[f].extra.forEach(([i, t]) => {
      const fv = faces[f], p = fv[i], q = fv[(i + 1) % fv.length];
      if (p === ed[0] && q === ed[1]) us.add(t); else if (p === ed[1] && q === ed[0]) us.add(1 - t);
    });
    for (const u of us) ties.push([edgeExpr(fl[0], e, u), edgeExpr(fl[1], e, u)]);
  });
  const kT = Math.tan(MAX_TILT * DEG) / LAYER, kR = Math.tan(RAMP_TILT * DEG) / LAYER;
  const ends = f => [off[f], off[f] + faces[f].length + pieces[f].extra.length];
  let prev = new Float64Array(nC), prevT = null, prevL = null;
  for (const rec of recs) {
    const T = rec.T, n = allIdx(nF).map(f => faceNormal(T, f)[2]);
    // Each face keeps the offsets it had, mirrored if it turned over. When the whole model
    // lies flat they are all solved again; otherwise only flat faces that turned over (the
    // tail tucked under in step 15) are, around the others held where they are, so faces
    // that did not move do not shift while those that bend (the legs) stand in the air.
    let d = prev.slice();
    const flip = allIdx(nF).map(f => !!prevT && faceNormal(prevT, f)[2] * n[f] < 0);
    flip.forEach((x, f) => { if (x) { const [c0, c1] = ends(f); for (let c = c0; c < c1; c++) d[c] = -d[c]; } });
    const flat = n.map(z => Math.abs(Math.abs(z) - 1) < 1e-9), all = flat.every(x => x);
    const free = flat.map((x, f) => x && (all || flip[f]));
    // pinned corners: the given heights of fixed faces
    const pin = new Map(), pinF = new Set(rec.fixed ? rec.fixed.keys() : []);
    if (rec.fixed) rec.fixed.forEach((hs, f) => hs.forEach((x, j) => pin.set(off[f] + j, x)));
    // freeze: the faces this fold did not move keep exactly the heights they rested at before it
    if (rec.freeze && prevT) faces.forEach((fv, f) => {
      if (fv.some(v => Math.hypot(T[v][0] - prevT[v][0], T[v][1] - prevT[v][1], T[v][2] - prevT[v][2]) > 1e-9)) return;
      if (rec.freeze !== true && !rec.freeze.has(f)) return;
      pinF.add(f); fv.forEach((v, j) => pin.set(off[f] + j, prevL[f] + prev[off[f] + j]));
    });
    if (free.some(x => x)) d = solveCorners(T, rec.levels, flat, free, d, all, rec.center, pin, pinF);
    const out = [];
    faces.forEach((fv, f) => {
      const [c0, c1] = ends(f), c = [];
      for (let q = c0; q < c1; q++) c.push(Math.round(d[q] * 100) / 100 || 0);
      if (c.some(x => x !== 0)) out.push([f, ...c]);
    });
    rec.kf.corners = out;
    prev = d; prevT = T; prevL = rec.levels;
  }
  function solveCorners(T, L, flat, free, keep, all, center = false, pin = new Map(), pinF = new Set()) {
    const pos = [];   // 2D position of each corner
    faces.forEach((fv, f) => {
      fv.forEach(v => pos.push([T[v][0], T[v][1]]));
      pieces[f].extra.forEach(([i, t]) => { const p = T[fv[i]], q = T[fv[(i + 1) % fv.length]]; pos.push([p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]); });
    });
    const tri = [];
    faces.forEach((fv, f) => pieces[f].polys.forEach(pg => { for (let j = 1; j < pg.length - 1; j++) {
      let cs = [off[f] + pg[0], off[f] + pg[j], off[f] + pg[j + 1]], p = cs.map(c => pos[c]);
      if (cross2(sub2(p[1], p[0]), sub2(p[2], p[0])) < 0) { p = [p[0], p[2], p[1]]; cs = [cs[0], cs[2], cs[1]]; }
      const xs = p.map(q => q[0]), ys = p.map(q => q[1]);
      tri.push({ f, p, cs, x0: Math.min(...xs), x1: Math.max(...xs), y0: Math.min(...ys), y1: Math.max(...ys) });
    } }));
    const bary = (t, q) => {
      const [A, B, C] = t.p, den = cross2(sub2(B, A), sub2(C, A));
      const wb = cross2(sub2(q, A), sub2(C, A)) / den, wc = cross2(sub2(B, A), sub2(q, A)) / den;
      return [1 - wb - wc, wb, wc];
    };
    const clip = (poly, a, b) => {
      const out = [], sd = q => cross2(sub2(b, a), sub2(q, a));
      for (let i = 0; i < poly.length; i++) {
        const p = poly[i], q = poly[(i + 1) % poly.length], sp = sd(p), sq = sd(q);
        if (sp >= 0) out.push(p);
        if ((sp >= 0) !== (sq >= 0)) { const t = sp / (sp - sq); out.push([p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]); }
      }
      return out;
    };
    // Gravity: every corner is drawn down to the table, or, for a model folded in half on its
    // side (center), to the middle of its thickness (between the floor level and the top).
    const lp = ['Minimize', ' obj: ' + ties.map((_, k) => `t${k}`).join(' + ') + ' + ' + allIdx(nC).map(c => `${GRAVITY} ${center ? 'a' : 'h'}${c}`).join(' + ') + ` + ${TOP_W} hmax`, 'Subject To'];
    allIdx(nC).forEach(c => lp.push(` m${c}: hmax - h${c} >= 0`));
    const floor0 = Math.min(...L) - (all ? 0 : 50);
    // center true: the middle between the floor and the top; a number: that height above the floor
    if (center === true) allIdx(nC).forEach(c => lp.push(` ca${c}: a${c} - h${c} + 0.5 hmax >= ${(-0.5 * floor0).toFixed(6)}`, ` cb${c}: a${c} + h${c} - 0.5 hmax >= ${(0.5 * floor0).toFixed(6)}`));
    else if (center) allIdx(nC).forEach(c => lp.push(` ca${c}: a${c} - h${c} >= ${(-(floor0 + center)).toFixed(6)}`, ` cb${c}: a${c} + h${c} >= ${(floor0 + center).toFixed(6)}`));
    const term = (w, c) => `${w >= 0 ? '+' : '-'} ${Math.abs(w).toFixed(9)} h${c}`;
    let r = 0;
    for (let i = 0; i < tri.length; i++) for (let j = i + 1; j < tri.length; j++) {
      const A = tri[i], B = tri[j];
      if (A.f === B.f || L[A.f] === L[B.f] || !flat[A.f] || !flat[B.f] || !free[A.f] && !free[B.f] || pinF.has(A.f) && pinF.has(B.f)) continue;
      if (A.x0 >= B.x1 || B.x0 >= A.x1 || A.y0 >= B.y1 || B.y0 >= A.y1) continue;
      let poly = A.p;
      for (let k = 0; k < 3 && poly.length; k++) poly = clip(poly, B.p[k], B.p[(k + 1) % 3]);
      if (poly.length < 3) continue;
      let ar = 0; for (let k = 0; k < poly.length; k++) ar += cross2(poly[k], poly[(k + 1) % poly.length]);
      if (Math.abs(ar) / 2 < 1e-9) continue;
      const [U, D] = L[A.f] > L[B.f] ? [A, B] : [B, A];
      for (const q of poly) {
        const wu = bary(U, q), wd = bary(D, q), t = [];
        for (let k = 0; k < 3; k++) { if (Math.abs(wu[k]) > 1e-9) t.push(term(wu[k], U.cs[k])); if (Math.abs(wd[k]) > 1e-9) t.push(term(-wd[k], D.cs[k])); }
        lp.push(` r${r++}: ${t.join(' ')} >= 1`);
      }
    }
    const ex = (E, sg) => E.filter(([, w]) => Math.abs(w) > 1e-12).map(([c, w]) => term(sg * w, c)).join(' ');
    ties.forEach(([E, F], k) => { lp.push(` ta${k}: t${k} ${ex(E, -1)} ${ex(F, 1)} >= 0`, ` tb${k}: t${k} ${ex(E, 1)} ${ex(F, -1)} >= 0`); });
    let s = 0;
    faces.forEach((fv, f) => free[f] && pieces[f].polys.forEach((pg, k) => {
      const K = rampFaces.has(f) || rampPiece.get(f) === k ? kR : kT;
      for (let i = 0; i < pg.length; i++) for (let j = i + 1; j < pg.length; j++) {
        const a = off[f] + pg[i], b = off[f] + pg[j];
        if (pin.has(a) && pin.has(b)) continue;
        const m = (K * Math.hypot(pos[a][0] - pos[b][0], pos[a][1] - pos[b][1])).toFixed(6);
        lp.push(` sa${s}: h${a} - h${b} <= ${m}`, ` sb${s++}: h${b} - h${a} <= ${m}`);
      }
    }));
    const floor = Math.min(...L) - (all ? 0 : 50);
    const bounds = [];
    faces.forEach((fv, f) => { const [c0, c1] = ends(f); for (let c = c0; c < c1; c++) bounds.push(pin.has(c) ? ` h${c} = ${pin.get(c)}` : free[f] ? ` h${c} >= ${floor}` : ` h${c} = ${L[f] + keep[c]}`); });
    if (center) allIdx(nC).forEach(c => bounds.push(` a${c} >= 0`));
    lp.push('Bounds', ...bounds, 'End');
    const res = highs.solve(lp.join('\n'));
    if (res.Status !== 'Optimal') throw new Error('corner levels: ' + res.Status);
    const h = allIdx(nC).map(c => res.Columns['h' + c].Primal);
    const d = new Float64Array(nC);
    faces.forEach((fv, f) => { const [c0, c1] = ends(f); for (let c = c0; c < c1; c++) d[c] = h[c] - L[f]; });
    if (process.env.CORNERS) {
      const val = E => E.reduce((acc, [c, w]) => acc + w * h[c], 0);
      let worst = 0; ties.forEach(([E, F]) => { worst = Math.max(worst, Math.abs(val(E) - val(F))); });
      console.log(`corner levels: ${r} overlap rows, widest crease ${worst.toFixed(1)} levels, top ${Math.max(...h).toFixed(1)} (faces ${Math.max(...L)})`);
    }
    return d;
  }
}
function allIdx(n) { return Array.from({ length: n }, (_, i) => i); }

for (let pass = 1; ; pass++) {
  try { run = main(); break; } catch (e) {
    if (!(e instanceof Restart)) throw e;
    console.log(`pass ${pass}: added crease "${e.message}", recomputing`);
    if (pass > 20) throw new Error('too many passes');
  }
}
const steps = run.steps.filter(st => !st.hidden), { assign } = run;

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
  name: 'Elephant',
  creasePattern: {
    file_spec: 1.1,
    file_creator: 'origami/authoring/elephant.mjs',
    frame_classes: ['creasePattern'],
    vertices_coords: coords.map(p => p.map(round)),
    vertices_labels: labels,
    faces_vertices: faces,
    edges_vertices: edges,
    edges_assignment: assign,
  },
  steps: steps.map(({ result, _levelsBefore, _ops, _op, hidden, ...s }) => s),
};
model.steps.forEach(st => st.keyframes.forEach(kf => { delete kf.noSettle; delete kf.center; delete kf.freeze; }));
const json = JSON.stringify(model);
const block = `MODELS.elephant = ${json};`;
const html = fs.readFileSync(HTML, 'utf8');
const B = '/* BEGIN GENERATED MODEL: elephant — written by authoring/elephant.mjs; edit that script, not this block */';
const E = '/* END GENERATED MODEL: elephant */';
const i0 = html.indexOf(B), i1 = html.indexOf(E);
if (i0 < 0 || i1 < 0) throw new Error('markers not found in index.html');
fs.writeFileSync(HTML, html.slice(0, i0 + B.length) + '\n' + block + '\n' + html.slice(i1));
console.log(`wrote ${json.length} bytes of model data (${nV} vertices, ${edges.length} edges, ${nF} faces, ${steps.length} steps)`);
