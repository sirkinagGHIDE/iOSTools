#!/usr/bin/env node
/* Authoring script for the Stingray model (from the 14-step photo sequence on
   epicorigami.blogspot.com, "The Stingray", 2013).

   Computes the crease pattern and every fold state with exact geometry, then writes the
   model data into ../index.html between the "BEGIN GENERATED MODEL: stingray" /
   "END GENERATED MODEL: stingray" markers.

   Run:  node origami/authoring/stingray.mjs

   Model space: sheet on the table in the XY plane, a square standing on a corner
   (corners at (+-sqrt2, 0) and (0, +-sqrt2), the same size as the other models), x right,
   y away from the viewer, z up. Front (colored) side = +z face normal when flat.

   Every crease is found by folding: a step asks for a crease along a line through the
   layers it folds (requireCut); the first time, the crease is mapped back to the flat
   sheet and the whole sequence is recomputed with the refined pattern.

   17 steps here for the source's 14: the kite base takes two (the diagonal is creased
   first), the model is turned over before folding it in half, and the last step is split
   into folding in half and opening the wings.
   Where the animation differs from the photos:
   - Source steps 6-7 (reverse folds): with stiff paper the creases meeting at the top and
     bottom points of the diamond can only fold together from the open sheet, so the kite
     flap opens out flat first and then everything folds at once.
   - Source step 9 tucks the point behind the flap (a crimp). Here it folds back on top
     of the flap (a pleat): same outline, the pleat's narrow band shows on the top side.
   - Source steps 10-11 (squash the tail's edges to the centre line) do not show how the
     paper at the base of the tail lies. Here the edge folds to the centre line and the
     paper at the base swings round into a small flap (a degree-4 vertex at the base of
     the tail), the only way found that leaves the body flat.
   - Source steps 12-13: the slanted folds end at the base of the tail, not at the pleat
     line, so they do not run under the pleat.
   - Source step 14: the wing creases start at the front point (A in the photo is a little
     behind it, which stiff paper cannot do). The fold in half is shown standing: the
     halves close like a tent on their edges (a mountain fold flat on the table would pass
     through the table), then the wings fold down from the upright model. */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const HTML = path.join(HERE, '..', 'index.html');
const DEG = Math.PI / 180;
const LAYER = +fs.readFileSync(HTML, 'utf8').match(/const LAYER_EPS = ([0-9.]+);/)[1];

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
const round = x => Math.round(x * 1e6) / 1e6 || 0;
const ekey = (a, b) => (a < b ? a + ',' + b : b + ',' + a);
const cross2 = (a, b) => a[0] * b[1] - a[1] * b[0];
const sub2 = (a, b) => [a[0] - b[0], a[1] - b[1]];
const smooth = t => { t = Math.min(1, Math.max(0, t)); return t * t * (3 - 2 * t); };
// Proper rigid map sending p0,p1,p2 to q0,q1,q2 (pairwise distances must match).
function rigidMap(p0, p1, p2, q0, q1, q2) {
  const frame = (a, b, c) => { const u = norm(sub(b, a)), n = norm(cross(u, sub(c, a))); return [u, cross(n, u), n]; };
  const F = frame(p0, p1, p2), G = frame(q0, q1, q2);
  return x => { const d = sub(x, p0), c = F.map(e => dot(d, e)); return add(q0, add(add(mul(G[0], c[0]), mul(G[1], c[1])), mul(G[2], c[2]))); };
}

/* ---------------- geometry of the design ----------------
   Kite base on the horizontal diagonal, long point to the right (R). The kite creases run
   from R at 22.5 degrees to the left edges, ending at P (upper) and Q (lower), x = s - 2.
   The left corner folds in along P-Q, so the outline becomes the triangle P-R-Q with the
   kite flaps' corners meeting at BX = (s - 2, 0). The 45-degree creases from BX end on the
   kite creases at TT = (0, 2 - s) and KB = (0, s - 2): after them the outline is the
   diamond BX-TT-R-KB. */
const s = Math.SQRT2;
const BX = [s - 2, 0];                    // where the kite flaps' corners meet (left point of the diamond)
const TT = [0, 2 - s], KB = [0, s - 2];   // top and bottom points of the diamond
const K22 = 22.5 * DEG;
const C_FOLD = 0.156, D_FOLD = 0.057;     // step 9: the point folds over at x = C_FOLD, step 10: back at x = D_FOLD
const TAIL_X = s - 2 * (C_FOLD - D_FOLD); // the tail's tip after the pleat
const L11 = 11.25 * DEG;                  // the tail's edges fold to the centre line: half its 22.5-degree half-angle
const Y_SQ = [D_FOLD, -(TAIL_X - D_FOLD) * Math.tan(L11)];   // base of the tail fold (lower half)
const P1_SQ = [C_FOLD, -Math.tan(K22) * (s - C_FOLD)];         // lower corner of the pleat band at x = C_FOLD
const P2_SQ = [D_FOLD, -Math.tan(K22) * (TAIL_X - D_FOLD)];    // lower corner where tail and band meet
// k2: the crease that lets the paper at the base swing round (Kawasaki at Y_SQ). Angles in
// the unfolded band/tail: the band unfolded about x = D_FOLD.
const K1_ANG = Math.atan2(P1_SQ[1] - Y_SQ[1], (2 * D_FOLD - C_FOLD) - D_FOLD);
const K2_ANG = K1_ANG + (180 - (90 - 11.25)) * DEG;
const K2_DIR = [Math.cos(K2_ANG), Math.sin(K2_ANG)];
const WING_A = [s - 2, 0];                                     // step 17: the wing crease runs from the front point A
const FRONT_CUT = 0.04;                                           // and just in front of it (x = D_FOLD)
const TAIL_CUT = 0.18;                                            // steps 16-17: tail faces split just behind the pleat (x = C_FOLD)
const WING_B = [0.276, (TAIL_X - 0.276) * Math.tan(L11)];      // to B on the tail's edge

/* ---------------- crease pattern ---------------- */
const BASE = (() => {
  const labels = ['C_L', 'C_B', 'C_R', 'C_T'], coords = [[-s, 0], [0, -s], [s, 0], [0, s]];
  return { labels, coords, faces: [[0, 1, 2, 3]] };
})();
let labels, coords, V, faces, nV, nF, edgeMap, edges, edgeFaces, flat;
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
  faces = BASE.faces.map(f => f.slice());
  const count = {};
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
    if (fi < 0) continue;                       // lies on an existing edge
    const f = faces[fi], i = f.indexOf(ip), j = f.indexOf(iq);
    const [lo, hi] = i < j ? [i, j] : [j, i];
    faces[fi] = f.slice(lo, hi + 1);
    faces.push([...f.slice(hi), ...f.slice(0, lo + 1)]);
  }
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
  flat = coords.map(p => [p[0], p[1], 0]);
}
const CUTS = [];
class Restart extends Error {}

function main() {
buildCP(CUTS);

/* ---------------- state helpers ---------------- */
const clone = S => S.map(p => p.slice());
const faceNormal = (S, f) => { const [a, b, c] = faces[f].map(v => S[v]); return norm(cross(sub(b, a), sub(c, a))); };
const faceCentroid = (S, f) => mul(faces[f].reduce((s, v) => add(s, S[v]), [0, 0, 0]), 1 / faces[f].length);
const flatCentroid0 = f => { const c = faceCentroid(S, f); return [c[0], c[1]]; };
const onLine2 = (p, L) => Math.abs(cross2(L.d, sub2(p, L.p))) / Math.hypot(L.d[0], L.d[1]) < 1e-6;
const side2 = (p, L) => Math.sign(cross2(L.d, sub2(p, L.p)));
const allFaces = () => faces.map((_, fi) => fi);
const vertsOf = fl => [...new Set(fl.flatMap(fi => faces[fi]))].sort((a, b) => a - b);
function applyHinge(S, list, A, B, ang) {
  const k = norm(sub(B, A)), out = clone(S);
  for (const v of list) out[v] = rotate(S[v], A, k, ang);
  return out;
}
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
const flatten = T => T.map(p => [p[0], p[1], Math.abs(p[2]) < 1e-6 ? 0 : p[2]]);

/* ---------------- step builder ---------------- */
let S = flat, sigma = new Array(nF).fill(0);
let levels = new Array(nF).fill(0);
const steps = [], allStates = [flat], midStates = [flat];
function step(def) { const st = { ...def, keyframes: [] }; steps.push(st); return st; }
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
// In a flat state, faces joined across an unfolded crease are one piece of paper: give
// them one height, so no step shows along the crease (see the elephant script).
function seamLevels(lv, T) {
  if (!T.every(p => Math.abs(p[2]) < 1e-6)) return lv;
  const par = [...Array(nF).keys()], find = x => (par[x] === x ? x : (par[x] = find(par[x])));
  const up = f => faceNormal(T, f)[2] > 0;
  edges.forEach((ed, e) => {
    const fl = edgeFaces[e];
    if (fl.length !== 2 || up(fl[0]) !== up(fl[1])) return;
    const A = T[ed[0]], k = norm(sub(T[ed[1]], A));
    const sd = f => Math.sign(cross(k, sub(faceCentroid(T, f), A))[2]);
    if (sd(fl[0]) !== sd(fl[1])) par[find(fl[0])] = find(fl[1]);
  });
  const below = [];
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
  return lv;
}
function hingeKF(st, ops, opts = {}) {
  let T = S, Th = S;
  const out = [];
  for (const op of ops) {
    const A = op.pa, B = op.pb;
    Th = applyHinge(Th, op.list, A, B, op.angle * DEG / 2);
    T = applyHinge(T, op.list, A, B, op.angle * DEG);
    const h = { vertices: op.list, angle: round(op.angle), axisPoints: [A.map(round), B.map(round)] };
    if (op.arrow === false) h.arrow = false;
    out.push(h);
  }
  T = flatten(T); midStates.push(Th);
  const kf = { hinges: out, ...opts.kf };
  if (opts.levels) {
    const lvB = seamLevels(opts.levels, T);
    // faces folded over on top fly clear above the stack on the way (as in the spider)
    if (opts.fly) {
      const mv = new Set(ops.flatMap(o => o.list));
      const moving = allFaces().filter(f => faces[f].some(v => mv.has(v)));
      const top = Math.max(...levels, ...lvB) + 1;
      const mA = Math.min(...moving.map(f => levels[f])), mB = Math.min(...moving.map(f => lvB[f]));
      const before = lvB.map(round), after = lvB.map(round);
      for (const f of moving) { before[f] = round(top + levels[f] - mA); after[f] = round(top + lvB[f] - mB); }
      kf.flight = { before, after };
    }
    levels = lvB.slice(); kf.layers = levels.map(round); sigma = sigmaFromLevels(T, levels);
  }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  return kf;
}
function positionsKF(st, T, opts = {}) {
  const kf = { positions: roundS(T), ...opts.kf };
  if (opts.levels) { levels = seamLevels(opts.levels, T).slice(); kf.layers = levels.map(round); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma.map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S); midStates.push(T);
  return kf;
}
// opts.dir: 'horizontal' (default, about a vertical line: left and right swap) or
// 'vertical' (about a horizontal line: near and far swap), as the page turns it.
function turnOverKF(st, opts = {}) {
  const vert = opts.dir === 'vertical';
  const xs = S.map(p => p[0]), cx = (Math.min(...xs) + Math.max(...xs)) / 2;
  const ys = S.map(p => p[1]), cy = (Math.min(...ys) + Math.max(...ys)) / 2;
  const T = S.map(p => (vert ? [p[0], 2 * cy - p[1], -p[2] || 0] : [2 * cx - p[0], p[1], -p[2] || 0]));
  st.keyframes.push({ turnOver: vert ? 'vertical' : 'horizontal', ...opts.kf });
  const lv = sigma.map((sg, f) => sg * (faceNormal(S, f)[2] >= 0 ? 1 : -1));
  const lo = Math.min(...lv), hi = Math.max(...lv);
  sigma = lv.map((l, f) => (lo + hi - l) * (faceNormal(T, f)[2] >= 0 ? 1 : -1));
  const llo = Math.min(...levels), lhi = Math.max(...levels);
  levels = levels.map(l => llo + lhi - l);
  S = T; allStates.push(S);
}
const cam = (p, t) => ({ position: p, target: t });

/* ---------------- creases ---------------- */
// Ask for a crease along a line (or segment) through the faces picked by opt.faces, as
// they lie in the current flat state. The first call records it in sheet coordinates and
// restarts the computation with the refined pattern.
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
    const toFlat = X => {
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
  CUTS.push({ name, segs });
  throw new Restart(name);
}

/* ---------------- layer order ---------------- */
// Final levels of a fold that ends flat, read off the geometry of Tnear (a state just
// before the end): for each pair of faces that overlap in the flat result Tflat, compare
// their heights over the shared area; where that is undecided, fallback(f, g) (true: f
// above g) decides. (As in the elephant script.)
function physLevels(Tnear, Tflat, fallback) {
  const aff = (f, T, U) => {
    const [i, j, k] = faces[f], o = T[i], e1 = sub2(T[j], o), e2 = sub2(T[k], o), det = cross2(e1, e2);
    return p => { const d = sub2(p, o), s1 = cross2(d, e2) / det, s2 = cross2(e1, d) / det;
      return add(U[i], add(mul(sub(U[j], U[i]), s1), mul(sub(U[k], U[i]), s2))); };
  };
  const inside = (f, p) => { const P = faces[f].map(v => Tflat[v]); let sg = 0;
    for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])); if (Math.abs(c) < 1e-9) return false; if (sg && Math.sign(c) !== sg) return false; sg = Math.sign(c); }
    return true; };
  const above = new Map(), why = new Map();
  const F = allFaces();
  for (const f of F) for (const g of F) if (f < g && overlap(Tflat, f, g)) {
    const pf = aff(f, Tflat, Tnear), pg = aff(g, Tflat, Tnear);
    let dz = 0, n = 0;
    // sample points of one face inside the other (finer, and the other way round, for slivers)
    for (const G of [12, 40]) for (const [h, k] of [[f, g], [g, f]]) {
      if (n) break;
      const P = faces[h].map(v => Tflat[v]);
      for (let a = 1; a < G; a++) for (let b = 1; a + b < G; b++) for (let t = 1; t < P.length - 1; t++) {
        const q = add(add(mul(P[0], (G - a - b) / G), mul(P[t], a / G)), mul(P[t + 1], b / G));
        if (inside(k, q)) { dz += pf(q)[2] - pg(q)[2]; n++; }
      }
    }
    if (!n) continue;                      // they only touch along an edge
    const up = Math.abs(dz / n) > 1e-4 ? dz > 0 : fallback(f, g);
    above.set(f + ',' + g, up); above.set(g + ',' + f, !up);
    const w = n && Math.abs(dz / n) > 1e-4 ? 'geo' + (dz / n).toFixed(4) : 'fb';
    why.set(f + ',' + g, w); why.set(g + ',' + f, w);
  }
  const out = new Array(nF).fill(0), state = new Array(nF).fill(0), stack = [];
  const visit = f => {
    if (state[f] === 2) return out[f];
    if (state[f] === 1) { const cyc = stack.slice(stack.indexOf(f)); throw new Error('physLevels: cyclic layer order ' + cyc.map(x => x + '[' + faces[x].map(v => labels[v]).join(' ') + ']').join(' > ') + ' | why ' + cyc.map((x, i) => why.get(x + ',' + cyc[(i + 1) % cyc.length])).join(',')); }
    stack.push(f);
    state[f] = 1;
    let m = -1;
    for (const g of F) if (g !== f && above.get(f + ',' + g)) m = Math.max(m, visit(g));
    stack.pop(); state[f] = 2; return (out[f] = m + 1);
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
// Levels while a fold runs from (TA, lvA) to (TB, lvB): a face that turns over keeps its
// old level until it has turned, then takes its new one; others blend.
function foldLevels(T, TA, lvA, TB, lvB, u) {
  return allFaces().map(f => {
    const nA = faceNormal(TA, f)[2], sA = nA >= 0, sB = faceNormal(TB, f)[2] >= 0, sT = faceNormal(T, f)[2] >= 0;
    if (Math.abs(nA) < 1e-3) return sT === sB ? lvB[f] : lvA[f];
    if (sA === sB) return lvA[f] + (lvB[f] - lvA[f]) * u;
    return sT === sA ? lvA[f] : lvB[f];
  });
}
// Fallback order for physLevels: faces moved together as one flipped piece swap order;
// everything else keeps the old order.
const flipFallback = (lv, groupOf, flipped) => (f, g) => {
  const gf = groupOf.get(f), gg = groupOf.get(g);
  if (gf !== undefined && gf === gg && flipped(gf)) return lv[f] < lv[g];
  return lv[f] > lv[g];
};

/* ---------------- folds ---------------- */
// Flat fold along a line: the faces picked on the side of `seed` turn over about it.
// o: { name, line: {p, d}, pick: fi => bool, seed: [x, y], dir: 'valley'|'mountain', dur }
function fold(st, o) {
  requireCut(o.name, { faces: o.pick, line: o.line });
  const sd = side2(o.seed, o.line);
  const moved = allFaces().filter(fi => o.pick(fi) && side2(faceCentroid(S, fi), o.line) === sd);
  const mset = new Set(moved);
  const list = vertsOf(moved).filter(v => !onLine2(S[v], o.line));
  const ls = new Set(list);
  faces.forEach((f, fi) => { if (!mset.has(fi) && f.some(v => ls.has(v))) throw new Error(`fold ${o.name}: face ${fi} would tear`); });
  const pa = [o.line.p[0], o.line.p[1], 0], pb = [o.line.p[0] + o.line.d[0], o.line.p[1] + o.line.d[1], 0];
  const ang = (o.dir === 'mountain' ? -1 : 1) * valleyAngle(S, list, pa, pb, 180);
  const Tn = applyHinge(S, list, pa, pb, ang * 0.97 * DEG), Tf = flatten(applyHinge(S, list, pa, pb, ang * DEG));
  const groupOf = new Map(moved.map(f => [f, 0]));
  const fb0 = flipFallback(levels, groupOf, () => true), up = o.dir !== 'mountain';
  const fb = (f, g) => (mset.has(f) !== mset.has(g) ? mset.has(f) === up : fb0(f, g));
  const lv = compactLevels(physLevels(Tn, Tf, fb), Tf);
  const before = levels.slice();
  hingeKF(st, [{ list, pa, pb, angle: ang }], { kf: { duration: o.dur }, levels: lv, fly: up });
  return { moved, list, pa, pb, ang, before };
}
// Unfold earlier folds. Levels come from the geometry again (not the levels from before
// the fold: other parts of the model may have changed since).
function undo(st, ops, dur) {
  let Tn = S, Tf = S;
  const mset = new Set(ops.flatMap(op => op.moved));
  for (const op of ops) { Tn = applyHinge(Tn, op.list, op.pa, op.pb, -op.ang * 0.97 * DEG); Tf = applyHinge(Tf, op.list, op.pa, op.pb, -op.ang * DEG); }
  Tf = flatten(Tf);
  const groupOf = new Map([...mset].map(f => [f, 0]));
  const fb0 = flipFallback(levels, groupOf, () => true);
  const fb = (f, g) => (mset.has(f) !== mset.has(g) ? !mset.has(f) : fb0(f, g));
  const lv = compactLevels(physLevels(Tn, Tf, fb), Tf);
  hingeKF(st, ops.map(op => ({ list: op.list, pa: op.pa, pb: op.pb, angle: -op.ang })), { kf: { duration: dur }, levels: lv, fly: true });
}
/* A degree-4 vertex O moving with one degree of freedom: the driver piece D turns about
   axis O-dA (static frame) by `angle`; piece G1 is hinged to D along O-q1, piece G2 to the
   static paper along O-q2; G1 and G2 share the edge O-P0. For each driver angle the shared
   edge's far end lies on two circles about the two hinge axes: their crossing gives G1 and
   G2. The branch starts at the root picked by `start` and is then followed continuously.
   o: { O, dA, angle, D: faces, G1: faces, q1, G2: faces, q2, P0, n, dur, start: X => score } */
function vertexFold(st, o) {
  const O = [...o.O, 0], dA = [...o.dA, 0], q1 = [...o.q1, 0], q2 = [...o.q2, 0], P0 = [...o.P0, 0];
  const kD = norm(sub(dA, O));
  const sign = (o.dir === 'mountain' ? -1 : 1) * valleyAngle(S, vertsOf(o.D).filter(v => len(cross(sub(S[v], O), kD)) > 1e-6), O, dA, 1);
  const r = len(sub(P0, O)), u2 = norm(sub(q2, O)), a2 = dot(sub(P0, O), u2), a1 = dot(sub(P0, O), norm(sub(q1, O)));
  const solve = phi => {
    const MD = p => rotate(p, O, kD, phi);
    const u1 = norm(sub(MD(q1), O)), c12 = dot(u1, u2);
    const det = 1 - c12 * c12;
    const al = (a1 - a2 * c12) / det, be = (a2 - a1 * c12) / det;
    const base = add(mul(u1, al), mul(u2, be)), w = cross(u1, u2), g2 = (r * r - dot(base, base)) / dot(w, w);
    const gm = Math.sqrt(Math.max(0, g2));
    return { MD, roots: [add(O, add(base, mul(w, gm))), add(O, add(base, mul(w, -gm)))] };
  };
  const S0 = S, lv0 = levels;
  const D = new Set(o.D), G1 = new Set(o.G1), G2 = new Set(o.G2);
  const stateAt = (phi, X) => {
    const { MD } = solve(phi);
    const m1 = rigidMap(O, q1, P0, O, MD(q1), X), m2 = rigidMap(O, q2, P0, O, q2, X);
    const T = clone(S0), set = new Map();
    const put = (v, p, who) => {
      if (set.has(v)) { if (len(sub(set.get(v), p)) > 1e-6) throw new Error(`vertexFold ${o.name}: vertex ${labels[v]} torn between pieces (${who})`); return; }
      set.set(v, p); T[v] = p;
    };
    faces.forEach((f, fi) => {
      const map = D.has(fi) ? MD : G1.has(fi) ? m1 : G2.has(fi) ? m2 : null;
      f.forEach(v => put(v, map ? map(S0[v]) : S0[v], fi));
    });
    return T;
  };
  // follow the branch
  const N = o.n || 24, M4 = N * 12, phis = [], Xs = [];
  let X = null;
  for (let i = 1; i <= M4; i++) {
    const phi = sign * o.angle * DEG * i / M4;
    const { roots } = solve(phi);
    X = X === null ? roots.sort((a, b) => o.start(b) - o.start(a))[0] : roots.sort((a, b) => len(sub(a, X)) - len(sub(b, X)))[0];
    phis.push(phi); Xs.push(X);
  }
  const Tf = flatten(stateAt(phis.at(-1), Xs.at(-1)));
  const off = Tf.reduce((m, p) => Math.max(m, Math.abs(p[2])), 0);
  if (off > 1e-6) throw new Error(`vertexFold ${o.name}: does not end flat (${off.toFixed(4)})`);
  const iN = Math.round(M4 * 0.97) - 1;
  // keyframes evenly spaced in how far the paper moves (largest vertex displacement)
  const cum = [0];
  let Tprev = S0;
  for (let i = 0; i < M4; i++) { const T = stateAt(phis[i], Xs[i]); cum.push(cum.at(-1) + T.reduce((m, p, v) => Math.max(m, len(sub(p, Tprev[v]))), 0)); Tprev = T; }
  const atU = u => { const d = u * cum.at(-1); let i = 1; while (i < M4 && cum[i] < d) i++; return i - 1; };
  const Tn = stateAt(phis[iN], Xs[iN]);
  const groupOf = new Map([...o.D.map(f => [f, 'D']), ...o.G1.map(f => [f, '1']), ...o.G2.map(f => [f, '2'])]);
  const flippedG = g => { const f = [...groupOf].find(([, x]) => x === g)[0]; return faceNormal(S0, f)[2] * faceNormal(Tf, f)[2] < 0; };
  const lvF = compactLevels(physLevels(Tn, Tf, flipFallback(lv0, groupOf, flippedG)), Tf);
  const before = levels.slice();
  // Crease marks: the page draws them by itself only for hinge folds. Here every edge
  // between two pieces that move differently is a crease of this fold; valley or mountain
  // as the page decides for hinges: where the moving face goes, seen from the camera side
  // of the face that moves less, halfway through.
  const Th = stateAt(phis[M4 >> 1], Xs[M4 >> 1]);
  const view = norm(sub(st.camera.position, st.camera.target));
  const creaseMarks = [];
  edges.forEach(([a, b]) => {
    const fl = allFaces().filter(f => faces[f].includes(a) && faces[f].includes(b));
    if (fl.length !== 2 || (groupOf.get(fl[0]) ?? '-') === (groupOf.get(fl[1]) ?? '-')) return;
    const moved = f => len(sub(faceCentroid(Th, f), faceCentroid(S0, f)));
    const [fs, fm] = moved(fl[0]) <= moved(fl[1]) ? fl : [fl[1], fl[0]];
    let n = faceNormal(Th, fs);
    if (dot(n, view) < 0) n = mul(n, -1);
    const mid = mul(add(Th[a], Th[b]), 0.5);
    creaseMarks.push({ edge: [a, b], type: dot(sub(faceCentroid(Th, fm), mid), n) >= 0 ? 'V' : 'M' });
  });
  for (let i = 1; i <= N; i++) {
    const u = smooth(i / N), k = atU(u);
    if (i === N) { positionsKF(st, Tf, { kf: { duration: o.dur / N, chain: true }, levels: lvF }); break; }
    // interpolate along the sampled branch at fraction u
    const T = stateAt(phis[k], Xs[k]);
    const kf = { duration: o.dur / N, ...(i > 1 ? { chain: true } : { creases: creaseMarks, ...(o.arrows ? { arrows: o.arrows } : {}) }) };
    positionsKF(st, T, { kf, levels: foldLevels(T, S0, lv0, Tf, lvF, u) });
  }
  return { before };
}

/* ---------------- STEP 1 — crease the diagonal ---------------- */
const AX = { p: [0, 0], d: [1, 0] };
const TOP = fi => faceCentroid(S, fi)[1] > 1e-9, BOT = fi => faceCentroid(S, fi)[1] < -1e-9;
const camTop = cam([0.25, -2.5, 2.9], [0.05, 0, 0]), camNear = cam([0.2, -1.8, 2.2], [0.05, 0, 0]);
{
  const st = step({
    title: 'Crease the diagonal',
    instruction: 'Turn the paper over, white side up, a corner pointing right. Valley fold in half along the horizontal diagonal and unfold.',
    camera: camTop,
  });
  turnOverKF(st, { kf: { duration: 1.2 } });
  const op = fold(st, { name: 'DIAG', line: AX, pick: () => true, seed: [0, 1], dur: 1.1 });
  undo(st, [op], 1.0);
}

/* ---------------- STEP 2 — kite base ---------------- */
const kiteT = { p: [s, 0], d: [-Math.cos(K22), Math.sin(K22)] }, kiteB = { p: [s, 0], d: [-Math.cos(K22), -Math.sin(K22)] };
let KITE_T, KITE_B, kiteOps;
{
  const st = step({
    title: 'Fold a kite base',
    instruction: 'Fold the upper right edge down to lie along the diagonal crease, then the lower right edge up to it.',
    camera: camTop,
  });
  const a = fold(st, { name: 'KITE_T', line: kiteT, pick: () => true, seed: [0, 1], dur: 1.3 });
  const b = fold(st, { name: 'KITE_B', line: kiteB, pick: fi => !a.moved.includes(fi), seed: [0, -1], dur: 1.3 });
  KITE_T = new Set(a.moved); KITE_B = new Set(b.moved); kiteOps = [a, b];
}

/* ---------------- STEP 3 — fold the left point over ---------------- */
const PQ = { p: [s - 2, 0], d: [0, 1] };
let LTRI, lOp;
{
  const st = step({
    title: 'Fold the left point over',
    instruction: 'Valley fold the left point over to the right, along the line where the kite flaps end, so it covers the white triangle.',
    camera: camTop,
  });
  lOp = fold(st, { name: 'PQ', line: PQ, pick: () => true, seed: [-1, 0], dur: 1.3 });
  LTRI = new Set(lOp.moved);
}

/* ---------------- STEP 4 — unfold ---------------- */
{
  const st = step({
    title: 'Unfold everything',
    instruction: 'Unfold the left point and both kite flaps. The creases stay.',
    camera: camTop,
  });
  undo(st, [lOp], 1.1);
  undo(st, [kiteOps[1]], 0.9);
  undo(st, [kiteOps[0]], 0.9);
}

/* ---------------- STEP 5 — left point in, kite flaps back on top ---------------- */
{
  const st = step({
    title: 'Fold the left point in, then the kite flaps',
    instruction: 'Valley fold the left point back over along the same crease. Then fold the two kite flaps back down on top of it.',
    camera: camTop,
  });
  fold(st, { name: 'PQ', line: PQ, pick: fi => LTRI.has(fi), seed: [-1, 0], dur: 1.2 });
  fold(st, { name: 'KITE_T', line: kiteT, pick: fi => KITE_T.has(fi), seed: [0, 1], dur: 1.1 });
  fold(st, { name: 'KITE_B', line: kiteB, pick: fi => KITE_B.has(fi), seed: [0, -1], dur: 1.1 });
}

/* ---------------- STEP 6 — fold the left edges to the centre line ---------------- */
const D45T = { p: BX, d: [1, 1] }, D45B = { p: BX, d: [1, -1] };
const leftOf = L => fi => side2(faceCentroid(S, fi), L) === side2([BX[0] - 1, 0], L);
let v45;
{
  const st = step({
    title: 'Fold the left edges to the centre',
    instruction: 'Valley fold the upper left edge down so it lies along the centre line, then the lower left edge up to it.',
    camera: camNear,
  });
  const a = fold(st, { name: 'D45T', line: D45T, pick: TOP, seed: [BX[0], 0.5], dur: 1.2 });
  const b = fold(st, { name: 'D45B', line: D45B, pick: BOT, seed: [BX[0], -0.5], dur: 1.2 });
  v45 = [a, b];
}

/* ---------------- STEPS 7-8 — reverse fold each side ---------------- */
// A reverse fold through K, where the 45-degree crease meets the kite crease: with stiff
// paper the four creases there (kite crease on both sides of K, the 45-degree crease in the
// layer under the flap and its mirror image in the flap) can only fold from the open sheet.
// So the kite flap opens out flat first, then all four fold together: the layers under the
// flap swing up inside while the flap folds back down over them.
function reverseSide(st, op, sgn) {
  undo(st, [op], 1.0);
  const half = sgn > 0 ? TOP : BOT, KITE = sgn > 0 ? KITE_T : KITE_B, K = sgn > 0 ? TT : KB;
  const L = sgn > 0 ? D45T : D45B;
  const isLeft = fi => side2(faceCentroid(S, fi), L) === side2([BX[0], sgn * 0.5], L) && !onLine2(faceCentroid(S, fi), L);
  const Dp = allFaces().filter(fi => half(fi) && isLeft(fi) && !KITE.has(fi));
  const G1 = allFaces().filter(fi => half(fi) && isLeft(fi) && KITE.has(fi));
  const G2 = allFaces().filter(fi => half(fi) && !isLeft(fi) && KITE.has(fi));
  const kq = sgn > 0 ? kiteT : kiteB;
  // open the kite flap
  const flap = new Set([...G1, ...G2]);
  fold(st, { name: sgn > 0 ? 'KITE_T' : 'KITE_B', line: kq, pick: fi => flap.has(fi), seed: flatCentroid0(G2[0]), dur: 1.0 });
  // the kite crease's end on the left edge (P or Q): on x = s - 2
  const tq = ((s - 2) - kq.p[0]) / kq.d[0];
  const PQpt = [s - 2, kq.p[1] + tq * kq.d[1]];
  // the flap's copy of the 45-degree crease: BX mirrored in the kite crease
  const dn = Math.hypot(kq.d[0], kq.d[1]), u = [kq.d[0] / dn, kq.d[1] / dn], w = sub2(BX, kq.p), t = w[0] * u[0] + w[1] * u[1];
  const P0 = [2 * (kq.p[0] + t * u[0]) - BX[0], 2 * (kq.p[1] + t * u[1]) - BX[1]];
  return vertexFold(st, {
    name: sgn > 0 ? 'REV_T' : 'REV_B', O: K, dA: BX, angle: 180, D: Dp, G1, q1: PQpt, G2, q2: [s, 0], P0,
    n: 30, dur: 2.4, start: X => X[2],
  });
}
{
  const st = step({
    title: 'Reverse fold the lower left edge',
    instruction: 'Unfold the lower flap. Lift the kite flap, fold the layers under it up along the same crease, and lay the kite flap back down so it hides them.',
    camera: camTop,
  });
  reverseSide(st, v45[1], -1);
}
{
  const st = step({
    title: 'Reverse fold the upper left edge',
    instruction: 'Repeat on the upper half.',
    camera: camTop,
  });
  reverseSide(st, v45[0], 1);
}

/* ---------------- STEP 9 — fold the right point over ---------------- */
const XC = { p: [C_FOLD, 0], d: [0, 1] }, XD = { p: [D_FOLD, 0], d: [0, 1] };
let FLAP;
{
  const st = step({
    title: 'Fold the right point over',
    fullLift: true,   // the turning layers keep their stack height while they stand
    instruction: 'Valley fold the right point over to the left, so it reaches past the left point.',
    camera: camTop,
  });
  const op = fold(st, { name: 'XC', line: XC, pick: () => true, seed: [1, 0], dur: 1.4 });
  FLAP = new Set(op.moved);
}

/* ---------------- STEP 10 — fold the point back: the tail ---------------- */
let TAIL;
{
  const st = step({
    title: 'Fold the point back',
    fullLift: true,   // the turning layers keep their stack height while they stand
    instruction: 'Valley fold the point back to the right a little short of the first fold, leaving a narrow pleat. This is the tail.',
    camera: camTop,
  });
  const op = fold(st, { name: 'XD', line: XD, pick: fi => FLAP.has(fi), seed: [-1, 0], dur: 1.4 });
  TAIL = new Set(op.moved);
}

/* ---------------- STEPS 11-12 — squash the tail's edges to the centre line ---------------- */
function squash(st, sgn) {
  const m = p => [p[0], -sgn * p[1]];   // design given for the lower half (sgn = -1)
  const Y = m(Y_SQ), P1 = m(P1_SQ), P2 = m(P2_SQ), A = [TAIL_X, 0];
  const ell = { p: Y, d: sub2(A, Y) }, k2 = { p: Y, d: m(K2_DIR) }, k1 = { p: Y, d: sub2(P1, Y) };
  const half = sgn < 0 ? BOT : TOP;
  const STRIP = fi => FLAP.has(fi) && !TAIL.has(fi);
  requireCut(sgn < 0 ? 'SQ_L_B' : 'SQ_L_T', { faces: fi => TAIL.has(fi) && half(fi), line: ell });
  requireCut(sgn < 0 ? 'SQ_K2_B' : 'SQ_K2_T', { faces: fi => TAIL.has(fi) && half(fi), line: k2 });
  requireCut(sgn < 0 ? 'SQ_K1_B' : 'SQ_K1_T', { faces: fi => STRIP(fi) && half(fi), seg: [Y, P1] });
  const out = p => side2(p, ell) !== side2([TAIL_X / 2, 0], ell);           // beyond the tail fold (toward the edge)
  const belowK2 = p => side2(p, k2) === side2(m([0.4, -0.45]), k2);
  const belowK1 = p => side2(p, k1) === side2(P2, k1);
  const cen = fi => faceCentroid(S, fi);
  const D = allFaces().filter(fi => TAIL.has(fi) && half(fi) && cen(fi)[0] > D_FOLD && out(cen(fi)) && !belowK2(cen(fi)));
  const G1 = allFaces().filter(fi => TAIL.has(fi) && half(fi) && cen(fi)[0] > D_FOLD && belowK2(cen(fi)));
  const G2 = allFaces().filter(fi => STRIP(fi) && half(fi) && belowK1(cen(fi)) && cen(fi)[0] < C_FOLD);
  return vertexFold(st, {
    name: sgn < 0 ? 'SQ_B' : 'SQ_T', O: Y, dA: A, angle: 180, D, G1, q1: add2(Y, k2.d), G2, q2: P1, P0: P2,
    n: 20, dur: 2.2, start: X => -sgn * X[1] + X[2],
  });
}
const add2 = (a, b) => [a[0] + b[0], a[1] + b[1]];
{
  const st = step({
    title: 'Squash the lower edge of the tail',
    instruction: 'Fold the lower edge of the tail up to the centre line. The paper at the base of the tail opens and squashes flat into a small flap.',
    camera: cam([0.6, -2.0, 2.2], [0.4, -0.15, 0]),
  });
  squash(st, -1);
}
{
  const st = step({
    title: 'Squash the upper edge of the tail',
    instruction: 'Repeat on the upper edge of the tail.',
    camera: cam([0.6, -1.6, 2.5], [0.4, 0.15, 0]),
  });
  squash(st, 1);
}

/* ---------------- STEPS 13-14 — fold the left points back ---------------- */
function finFold(st, sgn) {
  const K = sgn > 0 ? TT : KB, KITE = sgn > 0 ? KITE_T : KITE_B;
  // to the centre where the tail starts, clear of the pleat lying over the body there
  const L = { p: K, d: sub2([D_FOLD, 0], K) };
  const pick = fi => KITE.has(fi) && !FLAP.has(fi) && (sgn > 0 ? TOP(fi) : BOT(fi));
  return fold(st, { name: sgn > 0 ? 'FIN_T' : 'FIN_B', line: L, pick, seed: [BX[0] + 0.1, 0.02 * sgn], dur: 1.4 });
}
{
  const st = step({
    title: 'Fold the top layer back',
    fullLift: true,   // the turning layers keep their stack height while they stand
    instruction: 'Valley fold the left point of the top layer (upper half only) back to the right, at an angle, from the top point to the base of the tail.',
    camera: camNear,
  });
  finFold(st, 1);
}
{
  const st = step({
    title: 'Fold the lower layer back',
    fullLift: true,   // the turning layers keep their stack height while they stand
    instruction: 'Do the same with the lower half.',
    camera: camNear,
  });
  finFold(st, -1);
}

/* ---------------- STEP 15 — turn over ----------------
   About the centre line, so the nose stays on the left: the folds of steps 9-14 go to the
   underside, and folding in half then closes them inside the body. */
{
  const st = step({
    title: 'Turn over',
    instruction: 'Turn the model over from top to bottom, keeping the nose on the left.',
    camera: cam([0.3, -3.4, 2.6], [0.3, 0, 0.3]),
  });
  turnOverKF(st, { dir: 'vertical', kf: { duration: 1.2 } });
}

/* ---------------- STEPS 16-17 — fold in half, open the wings ----------------
   The flat folded-in-half state (lower half behind) is computed but never shown lying flat:
   a mountain fold on the table would push the lower half through it. Instead the halves
   close like a tent resting on its two edges, ending upright with the back on top. Then the
   wings fold down to either side along A-B, the back staying closed as a fin, and the model
   settles onto its wings (which tilts it nose down, the tail rising, as in the photo).
   Layer offsets stay constant through both steps: each half keeps its order from the
   inside out, so the closed halves touch along the back with no gap. A wing folds toward
   the inside of the back, so its inner layers stay on the crease and the outer ones swing
   wider, as real layers would. */
let HALF;
{
  // the flat folded state, for the layer order and for cutting the wing crease
  const st15 = step({
    title: 'Fold in half',
    instruction: 'Mountain fold the model in half along the centre line: the two halves swing down together and close, so it stands on its edges with the back on top.',
    camera: cam([0.45, -3.1, 1.5], [0.3, 0, 0.18]),
  });
  const moved = allFaces().filter(fi => faceCentroid(S, fi)[1] < 0);
  const mset = new Set(moved);
  const list = vertsOf(moved).filter(v => !onLine2(S[v], AX));
  const pa = [0, 0, 0], pb = [1, 0, 0];
  const ang = -valleyAngle(S, list, pa, pb, 180);
  const Tn = applyHinge(S, list, pa, pb, ang * 0.97 * DEG), F15 = flatten(applyHinge(S, list, pa, pb, ang * DEG));
  const fb0 = flipFallback(levels, new Map(moved.map(f => [f, 0])), () => true);
  const lv15 = compactLevels(physLevels(Tn, F15, (f, g) => (mset.has(f) !== mset.has(g) ? !mset.has(f) : fb0(f, g))), F15);
  HALF = mset;
  const S14 = S;
  S = F15;                                     // the wing crease is cut in the flat folded state
  const WL = { p: WING_A, d: sub2(WING_B, WING_A) };
  requireCut('WING', { faces: () => true, line: WL });
  // Behind the pleat the tail is only a few layers thick, but the long tail faces also lie
  // over the pleat's stack; a flat face has one offset, so they would stand out by the
  // pleat's height all along the tail (a wide strip along the closed back). Split those
  // faces (only those) just behind the pleat so the tail lies at its own thickness, and
  // likewise just in front of it for the body.
  const xr = fi => faces[fi].map(v => F15[v][0]);
  requireCut('TAIL', { faces: fi => Math.min(...xr(fi)) < TAIL_CUT - 0.05 && Math.max(...xr(fi)) > 0.6, line: { p: [TAIL_CUT, 0], d: [0, 1] } });
  // The same in front of the pleat: the body's outer faces reach over the pleat too.
  requireCut('FRONT', { faces: fi => Math.min(...xr(fi)) < FRONT_CUT - 0.1 && Math.max(...xr(fi)) > FRONT_CUT + 0.05, line: { p: [FRONT_CUT, 0], d: [0, 1] } });
  S = S14;
  const wing = fi => side2(faceCentroid(F15, fi), WL) === side2([-0.5, 0.5], WL);
  // sigma: each half in its order from the inside out (inner layers at +-1)
  const upF = allFaces().filter(f => !HALF.has(f)), loF = allFaces().filter(f => HALF.has(f));
  // depth from the inside within each half alone (the halves never cross), 0 innermost
  const inner = (set, key) => {
    const order = [...set].sort((f, g) => key(f) - key(g)), d = new Map();
    order.forEach((f, i) => {
      let m = -1;
      for (let j = 0; j < i; j++) { const g = order[j]; if (key(g) < key(f) && d.get(g) > m && overlap(F15, f, g)) m = d.get(g); }
      d.set(f, m + 1);
    });
    return d;
  };
  const dU = inner(upF, f => lv15[f]), dL = inner(loF, f => -lv15[f]);
  // Drawn at half the paper's thickness in these two steps: the closed body wraps 20-30
  // layers at the pleat, and at full spacing the strip where the outer sheet wraps them
  // shows as a block on the back. Half a layer apart still clears the crease lines' lift.
  const THIN = 0.5;
  const sig = allFaces().map(f => {
    const n = faceNormal(F15, f)[2] >= 0 ? 1 : -1;
    return THIN * (HALF.has(f) ? -(dL.get(f) + 1) * n : (dU.get(f) + 1) * n);
  });
  // crease marks (the page finds them by itself only for hinge folds): edges whose fold
  // angle changes, valley or mountain as the page decides for hinges
  const marks = (TA, TH, TB, camera) => {
    const view = norm(sub(camera.position, camera.target)), out = [];
    edges.forEach(([a, b]) => {
      const fl = allFaces().filter(f => faces[f].includes(a) && faces[f].includes(b));
      if (fl.length !== 2) return;
      const dih = T => dot(faceNormal(T, fl[0]), faceNormal(T, fl[1]));
      if (Math.abs(dih(TA) - dih(TB)) < 1e-3) return;
      const moved = f => len(sub(faceCentroid(TH, f), faceCentroid(TA, f)));
      const [fs, fm] = moved(fl[0]) <= moved(fl[1]) ? fl : [fl[1], fl[0]];
      let n = faceNormal(TH, fs);
      if (dot(n, view) < 0) n = mul(n, -1);
      const mid = mul(add(TH[a], TH[b]), 0.5);
      out.push({ edge: [a, b], type: dot(sub(faceCentroid(TH, fm), mid), n) >= 0 ? 'V' : 'M' });
    });
    return out;
  };
  const X = [1, 0, 0], O0 = [0, 0, 0];
  const DROOP = 4 * DEG;
  // aU, aL: each half's turn about the spine, from flat (the lower half is taken from its
  // unfolded position, the mirror image of where it lies folded: aL = pi is folded under);
  // w: the wings' turn about A-B, out from the back; pitch: the whole model about y.
  const pose = (aU, aL, w) => {
    const halfMap = lo => {
      const ang = lo ? aL : aU, my = lo ? -1 : 1;
      const base = p => rotate(lo ? [p[0], -p[1], -p[2]] : p, O0, X, ang);
      const ra = base([WING_A[0], WING_A[1], 0]), rb = base([WING_B[0], WING_B[1], 0]);
      const k = norm(sub(rb, ra)), nOut = sub(base([0, 0, lo ? -1 : 1]), base([0, 0, 0]));   // the half's outside (its top before folding)
      const probe = base([-0.5, 0.5, 0]);
      const sg = dot(sub(rotate(probe, ra, k, 0.05), probe), nOut) > 0 ? 1 : -1;  // wings turn outward
      return { base, wingMap: q => rotate(q, ra, k, sg * w), nOut };
    };
    const H = [halfMap(false), halfMap(true)];
    const T = clone(F15), set = new Map();
    faces.forEach((f, fi) => {
      const h = H[HALF.has(fi) ? 1 : 0];
      f.forEach(v => {
        let q = h.base(F15[v]);
        if (wing(fi)) q = h.wingMap(q);
        if (set.has(v) && len(sub(set.get(v), q)) > 1e-6) throw new Error(`wings: vertex ${labels[v]} torn`);
        set.set(v, q); T[v] = q;
      });
    });
    return T;
  };
  // the wing layers turn about the outside of their stack, which is the inside of the fold:
  // offset = sigma n + k (nRef - n), nRef the normal when the step starts (standing closed)
  const Hup = Math.max(...upF.map(f => dU.get(f) + 1)), Hlo = Math.max(...loF.map(f => dL.get(f) + 1));
  const piv = {};
  for (const f of allFaces()) if (wing(f)) {
    const up = !HALF.has(f), nOut = up ? 1 : -1;
    piv[f] = round(THIN * (up ? Hup : Hlo) * Math.sign(faceNormal(F15, f)[2] * nOut));
  }
  let nRef = null;
  // the page draws layers LAYER_EPS x (sheet extent / 2) apart
  const ext = k => Math.max(...coords.map(p => p[k])) - Math.min(...coords.map(p => p[k]));
  const EPS = LAYER * Math.max(ext(0), ext(1)) / 2;
  const rest = (T, pitch = 0, usePiv = false) => {
    const R = pitch ? T.map(p => rotate(p, O0, [0, 1, 0], pitch)) : T;
    let zmin = Infinity;
    faces.forEach((f, fi) => {
      const n = faceNormal(R, fi);
      let dz = sig[fi] * n[2];
      if (usePiv && piv[fi] !== undefined) dz += piv[fi] * (nRef[fi][2] - n[2]);
      dz *= EPS;
      f.forEach(v => { zmin = Math.min(zmin, R[v][2] + dz); });
    });
    return R.map(p => [p[0], p[1], p[2] - zmin]);
  };
  // STEP 16: a tent on its two edges, closing from flat (a = 0) to upright (a = pi)
  const N15 = 14;
  const S15 = S;
  for (let i = 1; i <= N15; i++) {
    const a = Math.PI * smooth(i / N15);
    const first = i > 1 ? { chain: true } : { creases: marks(S15, rest(pose(-Math.PI / 4, Math.PI / 4, 0)), rest(pose(-Math.PI / 2, Math.PI / 2, 0)), st15.camera) };
    positionsKF(st15, rest(pose(-a / 2, a / 2, 0)), { kf: { duration: 1.8 / N15, ...first }, sigma: sig });
  }
  // STEP 17
  const st = step({
    title: 'Open the wings',
    instruction: 'Valley fold each side down along the line from the front point to the base of the tail, so the wings spread out flat and the back stands up as a fin.',
    camera: cam([1.2, -2.6, 1.6], [0.3, 0, 0.1]),
  });
  const T0 = pose(-Math.PI / 2, Math.PI / 2, 0);
  nRef = allFaces().map(f => faceNormal(T0, f));
  const Tup = pose(-Math.PI / 2, Math.PI / 2, Math.PI / 2 - DROOP);
  // pitch that lays the wings level: their mean normal turned onto +z about y
  const wf = allFaces().filter(wing), nm = norm(wf.reduce((acc, f) => { const n = faceNormal(Tup, f); return add(acc, n[2] < 0 ? mul(n, -1) : n); }, [0, 0, 0]));
  const PITCH = -Math.atan2(nm[0], nm[2]);
  const N16 = 16;
  const S16 = S, wpose = u => rest(pose(-Math.PI / 2, Math.PI / 2, (Math.PI / 2 - DROOP) * u), PITCH * u, true);
  for (let i = 1; i <= N16; i++) {
    const first = i > 1 ? { chain: true } : { creases: marks(S16, wpose(0.5), wpose(1), st.camera) };
    positionsKF(st, wpose(smooth(i / N16)), { kf: { duration: 2.4 / N16, ...first }, sigma: sig });
  }
  st.offsetPivot = { state: 0, levels: piv };
}

/* ---------------- checks ---------------- */
const rest = edges.map(([a, b]) => len(sub(flat[a], flat[b])));
let worst = 0;
allStates.forEach((T, si) => edges.forEach(([a, b], e) => {
  const r = Math.abs(len(sub(T[a], T[b])) - rest[e]) / rest[e];
  worst = Math.max(worst, r);
  if (r > 1e-6) console.warn(`state ${si}: edge ${labels[a]}-${labels[b]} off by ${(r * 100).toFixed(4)}%`);
}));
console.log(`states: ${allStates.length}, worst edge error in keyframes: ${(worst * 100).toExponential(2)}%`);

/* ---------------- crease assignment from the folding sequence ---------------- */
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
  // Calibrate: step 1's fold along the diagonal is a valley fold seen from the white side,
  // so a mountain fold seen from the colored front.
  const eRef = edges.findIndex(([p, q], e) => Math.abs(coords[p][1]) < 1e-9 && Math.abs(coords[q][1]) < 1e-9 && edgeFaces[e].length === 2);
  if (eRef < 0) throw new Error('reference edge on the diagonal not found');
  const ref = sgn(midStates[1], eRef);          // halfway through the first fold
  if (!ref) throw new Error('reference edge is not folded in the first fold');
  midStates.forEach(T => edges.forEach((_, e) => {
    if (assign[e] !== 'F') return;
    const sv = sgn(T, e);
    if (sv) assign[e] = sv === ref ? 'M' : 'V';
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
    if (pass > 40) throw new Error('too many passes');
  }
}
const { steps, assign } = run;

/* ---------------- emit ---------------- */
const model = {
  name: 'Stingray',
  creasePattern: {
    file_spec: 1.1,
    file_creator: 'origami/authoring/stingray.mjs',
    frame_classes: ['creasePattern'],
    vertices_coords: coords.map(p => p.map(round)),
    vertices_labels: labels,
    faces_vertices: faces,
    edges_vertices: edges,
    edges_assignment: assign,
  },
  steps: steps.map(({ ...s }) => s),
};
const json = JSON.stringify(model);
const block = `MODELS.stingray = ${json};`;
let html = fs.readFileSync(HTML, 'utf8');
const B = '/* BEGIN GENERATED MODEL: stingray — written by authoring/stingray.mjs; edit that script, not this block */';
const E = '/* END GENERATED MODEL: stingray */';
if (html.indexOf(B) < 0) {
  const anchor = '/* END GENERATED MODEL: elephant */';
  const k = html.indexOf(anchor);
  if (k < 0) throw new Error('elephant end marker not found in index.html');
  html = html.slice(0, k + anchor.length) + '\n' + B + '\n' + E + html.slice(k + anchor.length);
}
const i0 = html.indexOf(B), i1 = html.indexOf(E);
fs.writeFileSync(HTML, html.slice(0, i0 + B.length) + '\n' + block + '\n' + html.slice(i1));
console.log(`wrote ${json.length} bytes of model data (${nV} vertices, ${edges.length} edges, ${nF} faces, ${steps.length} steps)`);
