#!/usr/bin/env node
/* Authoring script for the Spider model (one sheet, one scissors cut).

   Follows the 11-panel photo sequence: crease, square base, squash x4, kite fold and
   petal fold x4 (frog base), narrow, cut, fold the legs out, shape.
   The legs fold out with plain valley folds (the photo's reverse folds put each leg's end
   between its layers; the flat position is the same, the layer order near the crease is
   not). The cut is in the crease pattern from the start (edges 'C', corner vertices
   doubled) and shows from step 11 on.

   Computes the crease pattern and every fold state with exact geometry, then writes the
   model data into ../index.html between the "BEGIN GENERATED MODEL: spider" /
   "END GENERATED MODEL: spider" markers.

   Run:  node origami/authoring/spider.mjs     (SIDES=1 also logs page moves and layers per side)

   Model space: sheet on the table in the XY plane, -1..1, x right, y away from the
   viewer, z up. Front (colored) side = +z face normal when flat. */

import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
// HiGHS (LP solver, authoring only: cd origami/authoring && npm install) for the corner levels.
const highs = await createRequire(path.join(HERE, 'package.json'))('highs')();
const HTML = path.join(HERE, '..', 'index.html');
const R2 = Math.SQRT2, DEG = Math.PI / 180;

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
const round = x => Math.round(x * 1e5) / 1e5 || 0;   // 1e-5 of a 2-unit sheet: far below a pixel
const ekey = (a, b) => (a < b ? a + ',' + b : b + ',' + a);
const cross2 = (a, b) => a[0] * b[1] - a[1] * b[0];
const sub2 = (a, b) => [a[0] - b[0], a[1] - b[1]];
// Proper rigid map sending p0,p1,p2 to q0,q1,q2 (pairwise distances must match).
function rigidMap(p0, p1, p2, q0, q1, q2) {
  const frame = (a, b, c) => { const u = norm(sub(b, a)), n = norm(cross(u, sub(c, a))); return [u, cross(n, u), n]; };
  const F = frame(p0, p1, p2), G = frame(q0, q1, q2);
  return x => { const d = sub(x, p0), c = F.map(e => dot(d, e)); return add(q0, add(add(mul(G[0], c[0]), mul(G[1], c[1])), mul(G[2], c[2]))); };
}

/* ---------------- crease pattern ----------------
   Eight octants (O, E_d, C_c): O the centre, E_d an edge midpoint, C_c a corner. In octant
   coordinates (O = (0,0), E = (1,0), C = (1,1); t = tan 22.5 deg):
     P = (1, t)          squash crease O-P bisects the angle E-O-C
     Q = (1/r2, 1-1/r2)  on O-P, where the kite crease from C lands
     N = (1/r2, 0)       on the midline; Q-N is the petal fold's hinge line
     R = (1, t^2)        where the kite crease C-Q continues through the squashed layer
   Creases: O-P (squash), C-Q (kite, under layer), Q-R (kite, top layer), Q-N (petal
   hinge), Q-E (petal side). Each octant splits into:
     baseIn O-Q-C, baseSide Q-P-C        (the part next to the diagonal, stays put in a squash)
     topUp O-N-Q, petal N-E-Q, topSide Q-E-R + Q-R-P   (the part that squashes over) */
const t = R2 - 1, h = 1 / R2;
const CANON = { O: [0, 0], E: [1, 0], C: [1, 1], P: [1, t], Q: [h, 1 - h], N: [h, 0], R: [1, t * t] };
const SEGS = [['O', 'P'], ['C', 'Q'], ['Q', 'N'], ['Q', 'E'], ['Q', 'R']];
const CORNER = { BL: [-1, -1], BR: [1, -1], TR: [1, 1], TL: [-1, 1] };
const MID = { B: [0, -1], R: [1, 0], T: [0, 1], L: [-1, 0] };
const OCTANTS = [['B', 'BL'], ['L', 'BL'], ['L', 'TL'], ['T', 'TL'], ['T', 'TR'], ['R', 'TR'], ['R', 'BR'], ['B', 'BR']];
const octPoint = (oi, name) => {        // canonical point -> sheet coordinates in octant oi
  const [d, c] = OCTANTS[oi], E = MID[d], C = CORNER[c], [u, v] = CANON[name];
  return [u * E[0] + v * (C[0] - E[0]), u * E[1] + v * (C[1] - E[1])];
};
// The scissors cut (step 11) runs along each diagonal from the corner to X, halfway to the
// centre. The two octants at a corner each get their own copy of the corner vertex (C_c and
// C_c2), so the cut's two sides are separate edges; they lie together until the cut.
const SLIT = 0.5;
CANON.X = [SLIT, SLIT];
const secondAtCorner = oi => OCTANTS.findIndex(([, c]) => c === OCTANTS[oi][1]) !== oi;
const octLabel = (oi, name) => {
  const [d, c] = OCTANTS[oi];
  if (name === 'O') return 'O';
  if (name === 'E') return 'E_' + d;
  if (name === 'C') return 'C_' + c + (secondAtCorner(oi) ? '2' : '');
  if (name === 'X') return 'X_' + c;
  if (name === 'N') return 'N_' + d;
  return name + '_' + d + c;
};

/* Creases added by later steps ("cuts"): segments in canonical octant coordinates, applied
   to every octant (the folds they come from are the same on all eight). A step that needs
   one computes it in its folded state, records it, and the whole sequence is recomputed
   with the refined pattern (a restart). */
const EXTRA = [];
class Restart extends Error {}
// Corner levels (settleCorners): from this step on (1-based; the legs), max tilt of a face
// and of the bending strip at a leg crease, one level in model units (the layerGap below),
// and the weight that lets everything settle down once the creases are closed.
// LAYER is the page's default layer gap (LAYER_EPS in index.html: true to scale, 0.1 mm
// paper on a 15 cm sheet), read from the page so the two cannot drift apart.
const LAYER = +fs.readFileSync(HTML, 'utf8').match(/const LAYER_EPS = ([0-9.]+);/)[1];
const SETTLE_FROM = 12, MAX_TILT = 5, RAMP_TILT = 60, GRAVITY = 0.01;
// While the legs are folded out (steps 12-13) they stand off the stack slightly upward, as
// stiff paper does, instead of sagging to the table: each leg stays one flat plane hinged at
// its crease, tilted up only as far as it must be to clear the legs under it. Pairs 2 and 3
// would have to stand at 35-43 degrees to clear pair 1 next to their creases, so they are set
// to LEG_SET degrees instead and may pass through the legs under them.
const LEGS_UP_STEPS = new Set([12, 13]), LEG_SET = { 1: 10, 2: 15 };
function run() {
const SETTLE = [];          // keyframes whose end state gets corner levels (see settleCorners)
const RAMP_FACES = new Set(), SPLITS = [], RAMP_PIECE = new Map(), LEGS = [];
let labels = [], coords = [];
const faceOct = [];
let faces = [];
let PART = [];
const ORIGIN = [];   // face a later crease was cut from (pieces stay one layer while flat together)
function onSeg2(p, a, b) {
  const ab = sub2(b, a), ap = sub2(p, a), L = Math.hypot(ab[0], ab[1]);
  if (Math.abs(cross2(ab, ap)) / L > 1e-9) return false;
  const u = (ab[0] * ap[0] + ab[1] * ap[1]) / (L * L);
  return u > 1e-9 && u < 1 - 1e-9;
}
function inPoly(p, P) {
  for (let i = 0; i < P.length; i++) if (cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])) < 1e-9) return false;
  return true;
}
// A vertex at p for octant oi (any octant if oi is undefined): an existing one of that
// octant's, else a new one split into every edge through p that the octant has (an edge
// it shares with a neighbour splits on both sides; one side of the cut does not).
function ensureVertex(p, name, oi) {
  const byName = labels.indexOf(name);
  if (byName >= 0) return byName;
  const mine = fi => oi === undefined || faceOct[fi] === oi;
  const own = new Set(faces.flatMap((f, fi) => (mine(fi) ? f : [])));
  const i = coords.findIndex((q, j) => own.has(j) && Math.hypot(q[0] - p[0], q[1] - p[1]) < 1e-7);
  if (i >= 0) return i;
  const ownEdges = new Set(faces.flatMap((f, fi) => (mine(fi) ? f.map((a, k) => ekey(a, f[(k + 1) % f.length])) : [])));
  const v = coords.length; coords.push(p.slice()); labels.push(name);
  let placed = false;
  for (const f of faces) for (let k = 0; k < f.length; k++) {
    const a = f[k], b = f[(k + 1) % f.length];
    if (onSeg2(p, coords[a], coords[b]) && ownEdges.has(ekey(a, b))) { f.splice(k + 1, 0, v); placed = true; break; }
  }
  if (!placed) throw new Error(`vertex ${name} is not on an edge`);
  return v;
}
{
  const addV = (l, p) => { labels.push(l); coords.push(p); return coords.length - 1; };
  addV('O', [0, 0]);
  for (const c in CORNER) { addV('C_' + c, CORNER[c]); addV('C_' + c + '2', CORNER[c]); }
  for (const d in MID) addV('E_' + d, MID[d]);
  OCTANTS.forEach((_, oi) => {
    const f = ['O', 'E', 'C'].map(n => labels.indexOf(octLabel(oi, n)));
    const A = coords[f[0]], B = coords[f[1]], C = coords[f[2]];
    if (cross2(sub2(B, A), sub2(C, A)) < 0) f.reverse();
    faces.push(f); faceOct.push(oi);
  });
  // The cut's inner end: one vertex shared by both octants at the corner (O-X stays joined).
  OCTANTS.forEach((_, oi) => { if (!secondAtCorner(oi)) ensureVertex(octPoint(oi, 'X'), octLabel(oi, 'X')); });
  OCTANTS.forEach((_, oi) => {
    for (const [pn, qn] of SEGS) {
      const ip = ensureVertex(octPoint(oi, pn), octLabel(oi, pn), oi), iq = ensureVertex(octPoint(oi, qn), octLabel(oi, qn), oi);
      const mid = [(coords[ip][0] + coords[iq][0]) / 2, (coords[ip][1] + coords[iq][1]) / 2];
      const fi = faces.findIndex((f, k) => faceOct[k] === oi && f.includes(ip) && f.includes(iq) && inPoly(mid, f.map(v => coords[v])));
      if (fi < 0) throw new Error(`segment ${pn}-${qn} in octant ${oi} splits no face`);
      const f = faces[fi], i = f.indexOf(ip), j = f.indexOf(iq), [lo, hi] = i < j ? [i, j] : [j, i];
      faces[fi] = f.slice(lo, hi + 1);
      faces.push([...f.slice(hi), ...f.slice(0, lo + 1)]); faceOct.push(oi);
    }
  });
  // Part of its octant each face belongs to (by the canonical vertices it has).
  PART = faces.map((f, fi) => {
    const oi = faceOct[fi], has = n => f.includes(labels.indexOf(octLabel(oi, n)));
    if (has('C') && has('O')) return 'baseIn';
    if (has('C')) return 'baseSide';
    if (has('O')) return 'topUp';
    if (has('N')) return 'petal';
    return 'topSide';
  });
  faces.forEach((_, fi) => { ORIGIN[fi] = fi; });
  // Later creases: each piece lies inside one face of the pattern as it was when it was made.
  for (const cut of EXTRA) OCTANTS.forEach((_, oi) => cut.octs && !cut.octs.includes(oi) ? null : cut.segs.forEach(([pc, qc], k) => {
    const [d, c] = OCTANTS[oi], E = MID[d], C = CORNER[c];
    const toSheet = ([u, v]) => [u * E[0] + v * (C[0] - E[0]), u * E[1] + v * (C[1] - E[1])];
    const ip = ensureVertex(toSheet(pc), `${cut.name}_${d}${c}${k}a`, oi), iq = ensureVertex(toSheet(qc), `${cut.name}_${d}${c}${k}b`, oi);
    const mid = [(coords[ip][0] + coords[iq][0]) / 2, (coords[ip][1] + coords[iq][1]) / 2];
    const fi = faces.findIndex((f, j) => faceOct[j] === oi && f.includes(ip) && f.includes(iq) && inPoly(mid, f.map(v => coords[v])));
    if (fi < 0) return;                                  // lies on an existing edge
    const f = faces[fi], i = f.indexOf(ip), j = f.indexOf(iq), [lo, hi] = i < j ? [i, j] : [j, i];
    faces[fi] = f.slice(lo, hi + 1);
    faces.push([...f.slice(hi), ...f.slice(0, lo + 1)]); faceOct.push(oi); PART.push(PART[fi]); ORIGIN.push(ORIGIN[fi]);
  }));
}
// Start each loop on a non-collinear corner (the renderer takes the normal from the first three).
faces = faces.map(f => {
  for (let r = 0; r < f.length; r++) {
    const g = [...f.slice(r), ...f.slice(0, r)];
    if (Math.abs(cross2(sub2(coords[g[1]], coords[g[0]]), sub2(coords[g[2]], coords[g[0]]))) > 1e-6) return g;
  }
  throw new Error('degenerate face');
});
const nV = coords.length, nF = faces.length;
const V = {}; labels.forEach((l, i) => { V[l] = i; });
const edgeMap = new Map(), edges = [], edgeFaces = [];
faces.forEach((f, fi) => f.forEach((a, j) => {
  const b = f[(j + 1) % f.length], k = ekey(a, b);
  if (!edgeMap.has(k)) { edgeMap.set(k, edges.length); edges.push([Math.min(a, b), Math.max(a, b)]); edgeFaces.push([]); }
  edgeFaces[edgeMap.get(k)].push(fi);
}));
const edgeOf = (la, lb) => edgeMap.get(ekey(V[la], V[lb]));
// One-face edges inside the square are the two sides of the scissors cut.
const inside = ([a, b]) => [0, 1].every(k => Math.abs((coords[a][k] + coords[b][k]) / 2) < 1 - 1e-9);
const slitEdges = edges.filter((e, i) => edgeFaces[i].length === 1 && inside(e));
const octFaces = oi => faces.map((_, fi) => fi).filter(fi => faceOct[fi] === oi);
const partFaces = (oi, ...parts) => octFaces(oi).filter(fi => parts.includes(PART[fi]));
const vertsOf = fl => [...new Set(fl.flatMap(fi => faces[fi]))].sort((a, b) => a - b);
const allFaces = () => faces.map((_, fi) => fi);
const flat = coords.map(p => [p[0], p[1], 0]);
const vOf = (oi, n) => V[octLabel(oi, n)];

/* ---------------- state helpers ---------------- */
const clone = S => S.map(p => p.slice());
const faceNormal = (S, f) => { const [a, b, c] = faces[f].map(v => S[v]); return norm(cross(sub(b, a), sub(c, a))); };
const faceCentroid = (S, f) => mul(faces[f].reduce((s, v) => add(s, S[v]), [0, 0, 0]), 1 / faces[f].length);
const at = (S, x, y) => {
  const i = S.findIndex(p => Math.abs(p[0] - x) < 1e-6 && Math.abs(p[1] - y) < 1e-6 && Math.abs(p[2]) < 1e-6);
  if (i < 0) throw new Error(`no vertex at ${x},${y}`); return i;
};
const onLine = (p, A, k) => { const v = sub(p, A); return len(sub(v, mul(k, dot(v, k)))) < 1e-6; };
function applyHinge(S, list, A, B, ang) {
  const k = norm(sub(B, A)), out = clone(S);
  for (const v of list) out[v] = rotate(S[v], A, k, ang);
  return out;
}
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
const facesOf = list => { const s = new Set(list); return faces.map((f, fi) => (f.some(v => s.has(v)) ? fi : -1)).filter(i => i >= 0); };
function valleyAngle(S, list, A, B, deg) {
  const c0 = mul(list.reduce((s, v) => add(s, S[v]), [0, 0, 0]), 1 / list.length);
  const up = rotate(c0, A, norm(sub(B, A)), 10 * DEG)[2] > c0[2];
  return up ? deg : -deg;
}
function sigmaFromLevels(S, lv, dir = [0, 0, 1]) {
  return lv.map((l, f) => { const n = faceNormal(S, f); return l * (dot(n, dir) >= 0 ? 1 : -1); });
}
const roundS = S => S.map(p => p.map(round));
const flatten = S => S.map(p => [p[0], p[1], Math.abs(p[2]) < 1e-9 ? 0 : p[2]]);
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

// Real paper: a layer sits directly on the highest layer under it. Renumber the levels of
// a flat state to that (same order between every pair of overlapping faces, each face one
// above the highest face it overlaps from above), so a stack is as thick as its layer
// count wherever you look, and the two halves of the model do not get unrelated heights.
// Pieces of one sheet lying flat and joined (an unfolded crease between them, same level)
// stay at one height: the whole piece rests on the highest layer under any part of it.
function compactLevels(T, lv) {
  if (!allFaces().every(f => Math.abs(Math.abs(faceNormal(T, f)[2]) - 1) < 1e-9)) return lv;
  const root = allFaces();
  const find = f => (root[f] === f ? f : (root[f] = find(root[f])));
  edges.forEach((_, e) => {
    const fl = edgeFaces[e];
    if (fl.length !== 2) return;
    const [f, g] = fl;
    if (Math.abs(lv[f] - lv[g]) < 1e-9 && faceNormal(T, f)[2] * faceNormal(T, g)[2] > 0) root[find(f)] = find(g);
  });
  const grp = allFaces().map(find);
  const under = allFaces().map(() => new Set());
  for (let f = 0; f < nF; f++) for (let g = f + 1; g < nF; g++) {
    if (Math.abs(lv[f] - lv[g]) < 1e-9 || !overlap(T, f, g)) continue;
    if (lv[f] > lv[g]) under[grp[f]].add(grp[g]); else under[grp[g]].add(grp[f]);
  }
  // Longest chain from the table, per piece (a cycle means the grouping does not fit: fall
  // back to single faces).
  const memo = new Map(), busy = new Set();
  const height = r => {
    if (memo.has(r)) return memo.get(r);
    if (busy.has(r)) throw new Error('cycle');
    busy.add(r);
    let h = 0; for (const u of under[r]) h = Math.max(h, height(u) + 1);
    busy.delete(r); memo.set(r, h); return h;
  };
  try { return allFaces().map(f => height(grp[f])); } catch (e) {
    if (e.message !== 'cycle') throw e;
    const u1 = allFaces().map(() => []);
    for (let f = 0; f < nF; f++) for (let g = f + 1; g < nF; g++) {
      if (Math.abs(lv[f] - lv[g]) < 1e-9 || !overlap(T, f, g)) continue;
      if (lv[f] > lv[g]) u1[f].push(g); else u1[g].push(f);
    }
    const out = new Array(nF).fill(0);
    for (const f of allFaces().sort((a, b) => lv[a] - lv[b])) out[f] = u1[f].reduce((m, g) => Math.max(m, out[g] + 1), 0);
    return out;
  }
}
// Levels a moving set of faces flies at, clear above the whole stack: their own order
// before the turn (from lvA) and after it (from lvB), lifted over the highest level.
function flightLevels(moving, lvA, lvB) {
  const top = Math.max(...lvA, ...lvB) + 1;
  const mA = Math.min(...moving.map(f => lvA[f])), mB = Math.min(...moving.map(f => lvB[f]));
  const before = lvB.map(round), after = lvB.map(round);
  for (const f of moving) { before[f] = round(top + lvA[f] - mA); after[f] = round(top + lvB[f] - mB); }
  return { before, after };
}
/* ---------------- step builder ---------------- */
let S = flat, sigma = new Array(nF).fill(0);
let levels = new Array(nF).fill(0);
const steps = [], allStates = [flat];
const STEP_START = [];
function sideCount() { try { const top = sd => Math.max(...allFaces().filter(f => Math.sign(faceCentroid(S, f)[0] - S[V.O][0]) === sd).map(f => levels[f])); return `layers at the spine: ${spineStack(-1).length} left / ${spineStack(1).length} right; top level ${top(-1)} left / ${top(1)} right`; } catch (e) { return "-"; } }
function step(def) { if (process.env.SIDES && steps.length) console.log(`end of step ${steps.length}: ${sideCount()}`); const st = { ...def, keyframes: [] }; steps.push(st); STEP_START.push(allStates.length - 1); return st; }
function hingeKF(st, ops, opts = {}) {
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
    const hg = { vertices: op.list, angle: round(op.angle) };
    if (op.pa) hg.axisPoints = [op.pa.map(round), op.pb.map(round)]; else hg.axis = [op.a, op.b];
    if (op.arrow === false) hg.arrow = false;
    out.push(hg);
  }
  T = flatten(T);
  const kf = { hinges: out, ...opts.kf };
  if (opts.levels) opts = { ...opts, levels: compactLevels(T, opts.levels) };
  if (opts.levels) {
    const mv = new Set(ops.filter(o => !o.translate).flatMap(o => o.list));
    const moving = allFaces().filter(f => faces[f].some(v => mv.has(v)));
    const flatEnd = allFaces().every(f => Math.abs(Math.abs(faceNormal(T, f)[2]) - 1) < 1e-9);
    if (moving.length && flatEnd) kf.flight = flightLevels(moving, levels, opts.levels);
  }
  if (opts.levels) { kf.layers = opts.levels.map(round); levels = opts.levels.slice(); sigma = sigmaFromLevels(T, levels); }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  record(kf);
  return kf;
}
function positionsKF(st, T, opts = {}) {
  const kf = { positions: roundS(T), ...opts.kf };
  if (opts.levels) opts = { ...opts, levels: compactLevels(T, opts.levels) };
  if (opts.levels) { kf.layers = opts.levels.map(round); levels = opts.levels.slice(); sigma = sigmaFromLevels(T, levels); }
  if (opts.sigma) { kf.sigma = opts.sigma(T).map(round); sigma = kf.sigma; }
  st.keyframes.push(kf);
  S = T; allStates.push(S);
  record(kf);
  return kf;
}
// From SETTLE_FROM on, each keyframe's end state (positions and levels) is kept for the
// corner levels, worked out once the crease pattern is final.
function record(kf) { if (steps.length >= SETTLE_FROM) SETTLE.push({ kf, T: S, levels: levels.slice(), step: steps.length }); }
function turnOverKF(st, opts = {}) {
  // Mirrors the engine's turnOver: 180 deg about the bbox centre line, levels inverted.
  const xs = S.map(p => p[0]), cx = (Math.min(...xs) + Math.max(...xs)) / 2;
  const T = S.map(p => [2 * cx - p[0], p[1], -p[2] || 0]);
  const llo = Math.min(...levels), lhi = Math.max(...levels);
  // Inverted, then settled again from the table up: a piece that was low only because
  // little lay under it must not end up floating near the top after the turn.
  levels = compactLevels(T, levels.map(l => llo + lhi - l));
  const kf = { turnOver: 'horizontal', ...opts.kf, layers: levels.map(round) };
  st.keyframes.push(kf);
  sigma = sigmaFromLevels(T, levels);
  S = T; allStates.push(S);
  record(kf);
  // keep the spine (centre line through O) at x = 0
  const dx = -S[V.O][0];
  if (Math.abs(dx) > 1e-9 && !opts.noRecentre) hingeKF(st, [{ list: S.map((_, i) => i), translate: [dx, 0, 0] }], { kf: { duration: 0.35 } });
}
function foldUnfold(st, a, b, pred, dur) {
  const list = sideList(S, pred);
  const ang = valleyAngle(S, list, S[a], S[b], 180);
  const moved = facesOf(list);
  hingeKF(st, [{ list, a, b, angle: ang }], { kf: { duration: dur }, levels: faces.map((_, f) => (moved.includes(f) ? 1 : 0)) });
  hingeKF(st, [{ list, a, b, angle: -ang }], { kf: { duration: dur }, levels: new Array(nF).fill(0) });
}
// New stack levels after flat-folding `moved` faces onto the stack (their order reverses).
function stackFold(T, moved) {
  const ms = new Set(moved), out = levels.slice();
  let base = -Infinity;
  faces.forEach((_, f) => { if (!ms.has(f) && moved.some(m => overlap(T, f, m))) base = Math.max(base, levels[f]); });
  if (base === -Infinity) base = Math.min(...moved.map(m => levels[m])) - 1;
  const maxM = Math.max(...moved.map(m => levels[m]));
  moved.forEach(m => { out[m] = base + 1 + (maxM - levels[m]); });
  return out;
}
// Levels for keyframe state T of a fold from (TA, lvA) to (TB, lvB), u in 0..1: a face that
// turns over keeps its lvA level until it has turned, then takes lvB; others blend.
function foldLevels(T, TA, lvA, TB, lvB, u, still = null) {
  return allFaces().map(f => {
    if (still && still[f]) return lvB[f];
    const nA = faceNormal(TA, f)[2], sA = nA >= 0, sB = faceNormal(TB, f)[2] >= 0, sT = faceNormal(T, f)[2] >= 0;
    if (Math.abs(nA) < 1e-3) return sT === sB ? lvB[f] : lvA[f];
    if (sA === sB) return lvA[f] + (lvB[f] - lvA[f]) * u;
    return sT === sA ? lvA[f] : lvB[f];
  });
}
// Final levels of a fold that ends flat, read off the geometry: every pair of faces that
// overlap in Tflat is ordered by their heights in Tnear (the state just before flat);
// pairs Tnear leaves undecided keep their order in lv (reversed when both turned over).
function physLevels(Tnear, Tflat, lv, T0) {
  const turned = allFaces().map(f => (faceNormal(T0, f)[2] >= 0) !== (faceNormal(Tflat, f)[2] >= 0));
  const aff = (f, T, U) => {
    const [i, j, k] = faces[f], o = T[i], e1 = sub2(T[j], o), e2 = sub2(T[k], o), det = cross2(e1, e2);
    return p => { const d = sub2(p, o), s1 = cross2(d, e2) / det, s2 = cross2(e1, d) / det;
      return add(U[i], add(mul(sub(U[j], U[i]), s1), mul(sub(U[k], U[i]), s2))); };
  };
  const inside = (f, p) => { const P = faces[f].map(v => Tflat[v]); let sg = 0;
    for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(p, P[i])); if (Math.abs(c) < 1e-9) return false; if (sg && Math.sign(c) !== sg) return false; sg = Math.sign(c); }
    return true; };
  const above = new Map();
  const F = allFaces();
  for (const f of F) for (const g of F) if (f < g && overlap(Tflat, f, g)) {
    const pf = aff(f, Tflat, Tnear), pg = aff(g, Tflat, Tnear), P = faces[f].map(v => Tflat[v]);
    let dz = 0, n = 0;
    for (let a = 1; a < 12; a++) for (let b = 1; a + b < 12; b++) for (let k = 1; k < P.length - 1; k++) {
      const q = add(add(mul(P[0], (12 - a - b) / 12), mul(P[k], a / 12)), mul(P[k + 1], b / 12));
      if (inside(g, q)) { dz += pf(q)[2] - pg(q)[2]; n++; }
    }
    if (!n) {                          // thin overlap: sample g's side instead
      const G = faces[g].map(v => Tflat[v]);
      for (let a = 1; a < 24; a++) for (let b = 1; a + b < 24; b++) for (let k = 1; k < G.length - 1; k++) {
        const q = add(add(mul(G[0], (24 - a - b) / 24), mul(G[k], a / 24)), mul(G[k + 1], b / 24));
        if (inside(f, q)) { dz += pf(q)[2] - pg(q)[2]; n++; }
      }
    }
    if (!n) continue;                  // touching only along an edge or at a point
    const up = Math.abs(dz / n) > 1e-5 ? dz > 0 : (turned[f] && turned[g] ? lv[f] < lv[g] : lv[f] > lv[g]);
    above.set(f + ',' + g, up); above.set(g + ',' + f, !up);
  }
  // Pieces of one face split by a later crease, still flat against each other, are one layer.
  const grp = F.slice(), root = f => (grp[f] === f ? f : (grp[f] = root(grp[f])));
  edgeFaces.forEach(fs => {
    if (fs.length !== 2 || ORIGIN[fs[0]] !== ORIGIN[fs[1]]) return;
    if ([Tnear, Tflat].every(T => dot(faceNormal(T, fs[0]), faceNormal(T, fs[1])) > 1 - 1e-9)) grp[root(fs[0])] = root(fs[1]);
  });
  const members = new Map(); F.forEach(f => { const r = root(f); if (!members.has(r)) members.set(r, []); members.get(r).push(f); });
  const out = new Array(nF).fill(0), state = new Array(nF).fill(0);
  const visit = r => {
    if (state[r] === 2) return out[r];
    if (state[r] === 1) throw new Error(`physLevels: cyclic layer order at face ${r} (${faceOct[r]} ${PART[r]}) in step ${steps.length}`);
    state[r] = 1;
    let m = -1;
    for (const f of members.get(r)) for (const g of F) if (root(g) !== r && above.get(f + ',' + g)) m = Math.max(m, visit(root(g)));
    state[r] = 2; return (out[r] = m + 1);
  };
  F.forEach(f => visit(root(f)));
  return F.map(f => out[root(f)]);
}
// A compound fold given as a list of states ending flat: emits one positions keyframe per
// state, with levels from the geometry at the end and blended on the way.
function compoundKF(st, states, dur, first = {}, nearState = null) {
  const T0 = S, lv0 = levels.slice(), end = states.at(-1), near = nearState || states.at(-2) || T0;
  const lv1 = physLevels(near, end, lv0, T0);
  // Faces the fold does not move: re-stacking around them happens at once, not gradually
  // (a flap that turns over takes its final level as it passes vertical).
  const still = allFaces().map(f => faces[f].every(v => states.every(T => len(sub(T[v], T0[v])) < 1e-9)));
  // On the way the moving faces fly over the stack (see flightLevels), in their order
  // before the turn and after it.
  const moving = allFaces().filter(f => !still[f]);
  const fl = flightLevels(moving, lv0, lv1);
  const lvA = lv0.map((l, f) => (still[f] ? l : fl.before[f])), lvB = lv1.map((l, f) => (still[f] ? l : fl.after[f]));
  states.forEach((T, i) => {
    const u = (i + 1) / states.length;
    positionsKF(st, T, {
      kf: { duration: dur / states.length, ...(i ? { chain: true } : first) },
      levels: i === states.length - 1 ? lv1 : foldLevels(T, T0, lvA, end, lvB, u, still),
    });
  });
}

/* ---------------- STEP 1 — precrease (diagonals, then midlines from the back) ---------------- */
{
  const st = step({
    title: 'Crease the diagonals and the middle lines',
    instruction: 'Colored side up, valley fold in half along each diagonal and unfold. Turn the paper over and valley fold in half edge to edge both ways, unfolding each time.',
    camera: { position: [0.6, -3.4, 3.4], target: [0, 0, 0] },
  });
  foldUnfold(st, V.C_BL, V.C_TR, p => p[1] - p[0] > 1e-6, 1.0);
  foldUnfold(st, V.C_TL, V.C_BR, p => p[0] + p[1] > 1e-6, 1.0);
  turnOverKF(st, { kf: { duration: 1.2 } });
  foldUnfold(st, at(S, -1, 0), at(S, 1, 0), p => p[1] < -1e-6, 0.9);
  foldUnfold(st, at(S, 0, -1), at(S, 0, 1), p => p[0] < -1e-6, 0.9);
}

/* ---------------- STEP 2 — collapse into a square base ---------------- */
{
  const st = step({
    title: 'Collapse into a square base',
    instruction: 'White side up: bring the four corners up together so the edge midpoints fold inward. Flatten with two flaps on each side, open end toward you.',
    camera: { position: [1.5, -3.3, 2.8], target: [0, -0.1, 0.45] },
  });
  st.creases = [];
  for (const d in MID) st.creases.push({ edge: [V.O, V['N_' + d]], type: 'V' }, { edge: [V['N_' + d], V['E_' + d]], type: 'V' });
  // The diagonals: every edge along them (the cut's two sides included; later creases split them).
  const onDiag = v => Math.abs(Math.abs(coords[v][0]) - Math.abs(coords[v][1])) < 1e-9;
  edges.forEach(([a, b]) => { if (onDiag(a) && onDiag(b) && Math.sign(coords[a][0] * coords[b][0]) >= 0 && Math.sign(coords[a][1] * coords[b][1]) >= 0) st.creases.push({ edge: [a, b], type: 'M' }); });
  // 4-fold symmetric collapse with one degree of freedom (see flapping-bird.mjs, step 3).
  const S0 = S;
  const Cs = Object.keys(CORNER).map(c => V['C_' + c]);
  const az = v => Math.atan2(S0[v][1], S0[v][0]);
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
  const arrows = Cs.map(c => {
    const p = S0[c], pb = norm([-p[1], p[0], 0]);
    const ang = rotate(p, [0, 0, 0], pb, 10 * DEG)[2] > 0 ? 82 : -82;
    return { from: c, axisPoints: [[0, 0, 0], pb.map(round)], angle: ang };
  });
  alphas.forEach((a, i) => {
    const last = i === alphas.length - 1;
    positionsKF(st, collapsed(a * DEG), {
      kf: { duration: 2.4 / alphas.length, ...(i ? { chain: true } : { arrows }) },
      sigma: last ? () => new Array(nF).fill(0.5) : null,
    });
  });
  // Flatten: the four fins hinge on the vertical line through O and the corners.
  const zA = [0, 0, 0], zB = [0, 0, 1];
  const eAt = (x, y) => Object.keys(MID).map(d => V['E_' + d]).find(v => Math.abs(S0[v][0] - x) < 1e-6 && Math.abs(S0[v][1] - y) < 1e-6);
  const cAt = (x, y) => Cs.find(v => Math.abs(S0[v][0] - x) < 1e-6 && Math.abs(S0[v][1] - y) < 1e-6);
  const eNorth = eAt(0, 1), eSouth = eAt(0, -1), eWest = eAt(-1, 0), eEast = eAt(1, 0);
  const finN = flood(S, eNorth, zA, zB), finS = flood(S, eSouth, zA, zB);
  const cNE = cAt(1, 1), cNW = cAt(-1, 1), cSW = cAt(-1, -1), cSE = cAt(1, -1);
  const octLevel = {};
  octLevel[eNorth + ',' + cNE] = 3; octLevel[eNorth + ',' + cNW] = 2; octLevel[eWest + ',' + cNW] = 1; octLevel[eWest + ',' + cSW] = 0;
  octLevel[eEast + ',' + cNE] = 3; octLevel[eEast + ',' + cSE] = 2; octLevel[eSouth + ',' + cSE] = 1; octLevel[eSouth + ',' + cSW] = 0;
  const lv2 = faces.map((f, fi) => { const [d, c] = OCTANTS[faceOct[fi]]; return octLevel[V['E_' + d] + ',' + V['C_' + c]]; });
  hingeKF(st, [
    { list: finN, pa: zA, pb: zB, angle: 90 },
    { list: finS, pa: zA, pb: zB, angle: 90 },
  ], { kf: { duration: 1.1 } });
  const kfFlat = st.keyframes.at(-1);
  kfFlat.sigma = sigmaFromLevels(S, lv2, [0, 1, 0]).map(round);
  levels = lv2;
  // Lay it down, open end (the corners) toward the viewer.
  const all = S.map((_, i) => i);
  hingeKF(st, [
    { list: all, pa: [0, 0, 0], pb: [1, 0, 0], angle: 90 },
    { list: all, translate: [0, R2 / 2, 0] },
  ], { kf: { duration: 1.1 } });
}

/* ---------------- squash folds ---------------- */
// The spine: the centre line through O and the (coincident) corners of the base.
const spine = () => ({ A: S[V.O], B: S[V.C_BL] });
const spineX = () => S[V.O][0];
const octSide = (T, oi) => {            // +1 right of the spine, -1 left
  const c = faceCentroid(T, octFaces(oi)[0]);
  return Math.sign(c[0] - T[V.O][0]);
};
const octTop = oi => Math.max(...octFaces(oi).map(f => levels[f]));
const finPartner = oi => OCTANTS.findIndex(([d], k) => k !== oi && d === OCTANTS[oi][0]);
const squashed = new Set();             // octants whose fin is squashed
// The two top spine layers on the right are an unsquashed fin (both octants of it).
const finExposed = () => { const st = spineStack(1); return st.length > 1 && !squashed.has(st[0].oi) && st[1].oi === finPartner(st[0].oi); };
const petaled = new Set();
// Layers at the spine on one side (+1 right, -1 left), top first. Each octant has two:
// its under part ('B', joined to a neighbour along the diagonal) and its squashed-over part
// ('T', joined to its fin partner along the midline); other layers can lie between them.
const spineStack = side => {
  const { A, B } = spine(), dn = norm(sub(B, A));
  const q = add(add(A, mul(dn, 0.3)), [side * 0.02, 0, 0]);
  const out = [];
  allFaces().forEach(f => {
    const P = faces[f].map(v => S[v]);
    let sg = 0, inside = true;
    for (let i = 0; i < P.length && inside; i++) {
      const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(q, P[i]));
      if (Math.abs(c) < 1e-9 || (sg && Math.sign(c) !== sg)) inside = false; else sg = Math.sign(c);
    }
    if (inside) out.push({ oi: faceOct[f], k: PART[f] === 'topUp' ? 'T' : 'B', lv: levels[f], f });
  });
  return out.sort((a, b) => b.lv - a.lv);
};
const rightStack = () => [...new Set(spineStack(1).map(e => e.oi))];
// Top blocks of whole octants that can turn over like pages: the top k spine layers of a
// side, when they hold both layers of every octant they touch.
function pageBlocks(side) {
  const st = spineStack(side), out = [];
  for (let k = 1; k <= st.length; k++) {
    const set = new Set(st.slice(0, k).map(e => e.oi));
    if ([...set].every(oi => st.filter(e => e.oi === oi).every(e => st.indexOf(e) < k))) out.push([...set]);
  }
  return out;
}
// Turn the given octants over the spine to the other side.
function pageTurn(st, octs, dur) {
  const mf = octs.flatMap(octFaces), list = vertsOf(mf);
  const { A, B } = spine(), kk = norm(sub(B, A));
  const keepV = new Set(vertsOf(allFaces().filter(f => !mf.includes(f))));
  for (const v of list) if (keepV.has(v) && !onLine(S[v], A, kk)) throw new Error('pageTurn: moving half-pages are attached off the spine');
  const mv = list.filter(v => !onLine(S[v], A, kk));
  const ang = valleyAngle(S, mv, A, B, 180);
  const T = flatten(applyHinge(S, mv, A, B, ang * DEG));
  hingeKF(st, [{ list: mv, pa: A, pb: B, angle: ang }], { kf: { duration: dur }, levels: stackFold(T, mf) });
}
// Try move sequences on a scratch copy; return the first that satisfies goal().
function planMoves(goal, prefer) {
  const save = { S, levels, sigma, n: allStates.length };
  const scratch = { keyframes: [] };
  const restore = () => { S = save.S; levels = save.levels; sigma = save.sigma; allStates.length = save.n; };
  const run = seq => { for (const m of seq) { if (m.turn) turnOverKF(scratch, { noRecentre: true }); else pageTurn(scratch, m.octs, 1); } };
  for (const pre of prefer) {
    run(pre.turn ? [{ turn: true }] : []);
    const opts = pre.pages ? pageBlocks(pre.pages) : [null];
    for (const blk of opts) {
      const snap = { S, levels, sigma, n: allStates.length };
      let ok = false; try { if (blk) run([{ octs: blk }]); ok = goal(); } catch (e) { ok = false; }
      S = snap.S; levels = snap.levels; sigma = snap.sigma; allStates.length = snap.n;
      if (ok) { restore(); return [...(pre.turn ? [{ turn: true }] : []), ...(blk ? [{ octs: blk }] : [])]; }
    }
    restore();
  }
  throw new Error('planMoves: no move sequence reaches the goal');
}
function doMoves(st, seq, durTurn, durPage) {
  if (process.env.SIDES) console.log(`  step ${steps.length} moves: ${seq.map(m => (m.turn ? "turn over" : "page " + m.octs.join("+"))).join(", ") || "none"}`);
  for (const m of seq) { if (m.turn) turnOverKF(st, { kf: { duration: durTurn } }); else pageTurn(st, m.octs, durPage); }
}
// Squash the fin on top of the right side: lift it to vertical, open it, flatten it
// symmetrically on the spine. One degree of freedom (psi); the shared tip E stays in the
// fin's plane of symmetry, |E-O| = 1 and |E-P| = t fix it.
function squash(st, dur) {
  const o1 = rightStack()[0], o2 = finPartner(o1);
  if (!finExposed()) throw new Error('squash: top right flap is not an unsquashed fin');
  const { A: O, B: Cw } = spine(), a = norm(sub(Cw, O)), r = [1, 0, 0], z = [0, 0, 1];
  if (Math.abs(dot(a, r)) > 1e-9 || Math.abs(dot(a, z)) > 1e-9) throw new Error('squash: spine is not along y');
  if (len(cross(a, r)) < 0.5 || dot(cross(a, r), z) < 0) throw new Error('squash: unexpected spine direction');
  const S0 = S, E = vOf(o1, 'E');
  const base = oi => vertsOf(partFaces(oi, 'baseIn', 'baseSide'));
  const top = oi => vertsOf(partFaces(oi, 'topUp', 'petal', 'topSide'));
  const finV = vertsOf([...octFaces(o1), ...octFaces(o2)]).filter(v => !onLine(S0[v], O, a));
  const states = [];
  // (a) lift the fin to vertical, rigidly
  for (const ph of [15, 30, 45, 60, 75, 90]) states.push(applyHinge(S0, finV, O, Cw, ph * DEG));
  // (b) open and squash
  const at = psi => {
    const ps = Math.min(90, psi) * DEG, c = Math.cos(ps);
    const beta = 2 * t * c / (1 + t * t * c * c), alpha = 1 - beta * t * c;
    const Ew = add(O, add(mul(a, alpha), mul(z, beta)));
    const T = clone(S0);
    for (const [oi, phi] of [[o1, Math.PI / 2 + ps], [o2, Math.PI / 2 - ps]]) {
      for (const v of base(oi)) T[v] = rotate(S0[v], O, a, phi);
      const P = vOf(oi, 'P'), P1 = rotate(S0[P], O, a, phi);
      const m = rigidMap(S0[V.O], S0[P], S0[E], O, P1, Ew);
      for (const v of top(oi)) T[v] = m(S0[v]);
    }
    return T;
  };
  for (let k = 1; k <= 14; k++) {
    const psi = 90 * (1 - Math.cos(Math.PI * k / 28));  // ease toward flat
    states.push(k === 14 ? flatten(at(90)) : at(psi));
  }
  const arrows = [{ from: E, axisPoints: [O.map(round), Cw.map(round)], angle: 180 }];
  compoundKF(st, states, dur, { arrows }, at(89.5));
  squashed.add(o1); squashed.add(o2);
}

/* ---------------- STEP 3 — squash fold ---------------- */
const cam = (p, tg) => ({ position: p, target: tg });
{
  const st = step({
    title: 'Squash fold a flap', fullLift: true,
    instruction: 'Lift the top right flap so it stands straight up. Open its layers and press it down flat, so its folded edge lies on the centre line.',
    camera: cam([0.6, -1.55, 1.85], [0, -0.15, 0.1]),
  });
  squash(st, 2.8);
}
/* ---------------- STEP 4 — squash the other three flaps ---------------- */
{
  const st = step({
    title: 'Squash the other three flaps', fullLift: true,
    instruction: 'Turn the model over and squash the top right flap the same way. Turn the right flap over to the left like a page and squash the flap under it. Turn over and do the same on that side.',
    camera: cam([0.6, -1.55, 1.85], [0, -0.15, 0.1]),
  });
  const PREF = [{ turn: true }, { pages: 1 }, { turn: true, pages: 1 }, { pages: -1 }, { turn: true, pages: -1 }];
  for (let n = 0; n < 3; n++) {
    doMoves(st, planMoves(finExposed, PREF), 1.0, 0.8);
    squash(st, 1.8);
  }
}

/* ---------------- kite fold and petal fold of a squashed flap ---------------- */
// The squashed flap in front: the two top half-pages (one each side of the spine) that
// share a midline.
function kiteExposed() {
  const R = spineStack(1)[0], L = spineStack(-1)[0];
  return !!(R && L && R.k === 'T' && L.k === 'T' && finPartner(R.oi) === L.oi);
}
function frontKite() {
  if (!kiteExposed()) throw new Error('frontKite: no squashed flap lies open in front');
  return [spineStack(-1)[0].oi, spineStack(1)[0].oi];
}
function kiteFold(st, dur) {
  const kite = frontKite();
  const ops = kite.map(oi => {
    const P = vOf(oi, 'P'), A = S[vOf(oi, 'C')], B = S[vOf(oi, 'R')], k = norm(sub(B, A));
    const off = v => !onLine(S[v], A, k), side = v => Math.sign(cross2(sub2(B, A), sub2(S[v], A)));
    const ps = side(P);
    // the flap: every face of the half-page's side parts that lies on P's side of the crease
    const flap = partFaces(oi, 'baseSide', 'topSide').filter(f => faces[f].every(v => !off(v) || side(v) === ps));
    const list = vertsOf(flap).filter(off);
    return { list, a: vOf(oi, 'C'), b: vOf(oi, 'R'), angle: valleyAngle(S, list, A, B, 180) };
  });
  let T = S; ops.forEach(o => { T = applyHinge(T, o.list, T[o.a], T[o.b], o.angle * DEG); });
  T = flatten(T);
  let lv = levels;
  const save = levels;
  ops.forEach(o => { levels = lv; lv = stackFold(T, facesOf(o.list)); });
  levels = save;
  hingeKF(st, ops, { kf: { duration: dur }, levels: lv });
  return ops;
}
// Petal fold: the top layer's triangle below the hinge line Q-Q lifts up (only its tip E
// moves); each side folds in: the under layer's side (Q-P-C) turns about the kite crease
// Q-C, and the top layer's side (Q-E-P) follows from |E-P| = t.
function petalFold(st, dur) {
  const kite = frontKite(), E = vOf(kite[0], 'E');
  const Ql = S[vOf(kite[0], 'Q')], Qr = S[vOf(kite[1], 'Q')];
  const S0 = S;
  const kq = norm(sub(Qr, Ql));
  const lift = rotate(S0[E], Ql, kq, 10 * DEG)[2] > S0[E][2] ? 1 : -1;
  const gam = kite.map(() => 0);
  const states = [];
  const TH = [8, 18, 30, 44, 58, 72, 86, 100, 114, 128, 142, 154, 164, 172, 177, 179.5, 180];
  for (const th of TH) {
    const T = clone(S0);
    T[E] = rotate(S0[E], Ql, kq, lift * th * DEG);
    for (const oi of kite) {
      const m = rigidMap(S0[vOf(oi, 'Q')], S0[vOf(oi, 'N')], S0[E], S0[vOf(oi, 'Q')], S0[vOf(oi, 'N')], T[E]);
      for (const v of vertsOf(partFaces(oi, 'petal'))) T[v] = m(S0[v]);
    }
    kite.forEach((oi, i) => {
      const P = vOf(oi, 'P'), C = vOf(oi, 'C'), Q = vOf(oi, 'Q'), R = vOf(oi, 'R');
      const kc = norm(sub(S0[Q], S0[C]));
      const s = rotate(S0[P], S0[C], kc, 10 * DEG)[2] > S0[P][2] ? 1 : -1;
      const Pg = g => rotate(S0[P], S0[C], kc, s * g);
      const f = g => len(sub(Pg(g), T[E])) - t;
      const g = th === 180 ? Math.PI : rootNear(f, gam[i], 0.6, 240);
      if (g === null) throw new Error(`petalFold: no side position at ${th} deg`);
      gam[i] = g;
      T[P] = Pg(g);
      const m = rigidMap(S0[Q], S0[E], S0[P], T[Q], T[E], T[P]);
      for (const v of vertsOf(partFaces(oi, 'topSide'))) T[v] = m(S0[v]);
      for (const v of vertsOf(partFaces(oi, 'baseSide'))) if (v !== P) T[v] = rotate(S0[v], S0[C], kc, s * g);
    });
    states.push(th === 180 ? flatten(T) : T);
  }
  const arrows = [
    { from: E, axisPoints: [Ql.map(round), Qr.map(round)], angle: lift * 180 },
  ];
  const near = states.splice(TH.indexOf(179.5), 1)[0];   // layer order only, not a keyframe
  compoundKF(st, states, dur, { arrows }, near);
  kite.forEach(oi => petaled.add(oi));
}
function bisect(f, lo, hi, it = 60) { let flo = f(lo); for (let i = 0; i < it; i++) { const m = (lo + hi) / 2, fm = f(m); if ((fm < 0) === (flo < 0)) { lo = m; flo = fm; } else hi = m; } return (lo + hi) / 2; }
function rootNear(f, x0, span, n = 720) {
  let best = null;
  for (let i = -n; i < n; i++) {
    const a = x0 + span * i / n, b = x0 + span * (i + 1) / n, fa = f(a), fb = f(b);
    if (fa === 0) { if (best === null || Math.abs(a - x0) < Math.abs(best - x0)) best = a; continue; }
    if ((fa < 0) !== (fb < 0)) { const r = bisect(f, a, b); if (best === null || Math.abs(r - x0) < Math.abs(best - x0)) best = r; }
  }
  return best;
}

// The kite flaps (two layers that stand on edge together): keep their layer gap while vertical.
const SIDE_FACES = allFaces().filter(f => PART[f] === 'baseSide' || PART[f] === 'topSide');
/* ---------------- STEP 5 — kite fold, unfold ---------------- */
{
  const st = step({
    title: 'Fold the lower edges to the centre', fullLift: true,
    instruction: 'On the front flap, fold both lower edges in to the centre line. Crease firmly, then unfold.',
    camera: cam([0.35, -1.45, 1.75], [0, -0.12, 0.05]),
  });
  st.steepSigma = 1; st.steepFaces = SIDE_FACES;
  const lv0 = levels.slice();
  const ops = kiteFold(st, 1.2);
  hingeKF(st, ops.slice().reverse().map(o => ({ ...o, angle: -o.angle })), { kf: { duration: 1.0 }, levels: lv0 });
}
/* ---------------- STEP 6 — petal fold ---------------- */
{
  const st = step({
    title: 'Petal fold', fullLift: true,
    instruction: 'Lift the bottom edge of the top layer up along the line between the ends of the creases you just made. The sides fold in along those creases; flatten.',
    camera: cam([0.45, -1.5, 1.8], [0, -0.12, 0.1]),
  });
  petalFold(st, 2.6);
}
/* ---------------- STEP 7 — repeat on the other three flaps: frog base ---------------- */
{
  const st = step({
    title: 'Repeat on the other three flaps', fullLift: true,
    instruction: 'Turn over and repeat steps 5–6. Then turn the two top right layers over to the left like pages and repeat on the flap underneath; turn over and do the same. This is the frog base.',
    camera: cam([0.45, -1.5, 1.8], [0, -0.12, 0.1]),
  });
  const once = () => {
    const lv0 = levels.slice();
    const ops = kiteFold(st, 0.7);
    hingeKF(st, ops.slice().reverse().map(o => ({ ...o, angle: -o.angle })), { kf: { duration: 0.6 }, levels: lv0 });
    petalFold(st, 1.8);
  };
  st.steepSigma = 1; st.steepFaces = SIDE_FACES;
  const goal = () => kiteExposed() && !petaled.has(spineStack(1)[0].oi);
  const PREF = [{ turn: true }, { pages: 1 }, { turn: true, pages: 1 }, { pages: -1 }, { turn: true, pages: -1 }];
  for (let n = 0; n < 3; n++) {
    doMoves(st, planMoves(goal, PREF), 1.0, 0.9);
    once();
  }
  st.result = 'Frog base.';
}

/* ---------------- narrowing ---------------- */
// Line through a convex flat face (current state) -> the piece inside it, in sheet coords.
function clipToFace(f, A, D) {
  const P = faces[f].map(v => S[v]);
  let ar = 0; for (let i = 0; i < P.length; i++) ar += cross2(P[i], P[(i + 1) % P.length]);
  const sg = Math.sign(ar);
  let t0 = -Infinity, t1 = Infinity;
  for (let i = 0; i < P.length; i++) {
    const e = sub2(P[(i + 1) % P.length], P[i]);
    const c0 = sg * cross2(e, sub2(A, P[i])), c1 = sg * cross2(e, D);
    if (Math.abs(c1) < 1e-12) { if (c0 < 1e-9) return null; continue; }
    const u = -c0 / c1;
    if (c1 > 0) t0 = Math.max(t0, u); else t1 = Math.min(t1, u);
  }
  if ((t1 - t0) * Math.hypot(D[0], D[1]) < 1e-6) return null;
  const fv = faces[f];
  const toFlat = X => {
    for (let j = 1; j < fv.length - 1; j++) {
      const a = fv[0], b = fv[j], c = fv[j + 1];
      const d = cross2(sub2(S[b], S[a]), sub2(S[c], S[a]));
      if (Math.abs(d) < 1e-9) continue;
      const w1 = cross2(sub2(X, S[a]), sub2(S[c], S[a])) / d, w2 = cross2(sub2(S[b], S[a]), sub2(X, S[a])) / d;
      return [0, 1].map(k => coords[a][k] + w1 * (coords[b][k] - coords[a][k]) + w2 * (coords[c][k] - coords[a][k]));
    }
    throw new Error('degenerate face');
  };
  return [toFlat([A[0] + t0 * D[0], A[1] + t0 * D[1]]), toFlat([A[0] + t1 * D[0], A[1] + t1 * D[1]])];
}
// Record a crease along a line through all faces of octant oi (current flat state), in
// canonical octant coordinates, and restart.
function requireCut(name, oi, A, D, octs = null) {
  if (EXTRA.some(c => c.name === name)) return;
  const [d, c] = OCTANTS[oi], E = MID[d], C = CORNER[c], CE = sub2(C, E);
  const canon = p => [p[0] * E[0] + p[1] * E[1], p[0] * CE[0] + p[1] * CE[1]];
  const segs = [];
  for (const f of octFaces(oi)) {
    if (Math.abs(Math.abs(faceNormal(S, f)[2]) - 1) > 1e-6) throw new Error(`cut ${name}: face ${f} is not flat`);
    const pq = clipToFace(f, A, D);
    if (pq) segs.push(pq.map(canon));
  }
  if (!segs.length) throw new Error(`cut ${name} crosses no face`);
  EXTRA.push({ name, segs, ...(octs ? { octs } : {}), ...(name.startsWith('leg') ? { yIn: legYIn[oi] } : {}) });
  throw new Restart(name);
}
const narrowed = new Set();
// The fold that lays a half-page's lower edge (Q-C) on the spine: the bisector at C.
function narrowOp(oi) {
  const C = S[vOf(oi, 'C')], O = S[V.O], Q = S[vOf(oi, 'Q')];
  const u = norm(sub(O, C)), w = norm(sub(Q, C)), D = norm(add(u, w));
  requireCut('nar', oi, C, D);
  const sideOf = p => Math.sign(cross2(D, sub2(p, C)));
  const qs = sideOf(Q);
  const moved = octFaces(oi).filter(f => {
    const sides = faces[f].map(v => sideOf(S[v]) * (Math.abs(cross2(D, sub2(S[v], C))) < 1e-7 ? 0 : 1));
    if (sides.some(x => x === qs) && sides.some(x => x === -qs)) throw new Error(`narrow: face ${f} straddles the crease`);
    return sides.some(x => x === qs);
  });
  const list = vertsOf(moved).filter(v => Math.abs(cross2(D, sub2(S[v], C))) > 1e-7);
  const keepV = new Set(vertsOf(allFaces().filter(f => !moved.includes(f))));
  for (const v of list) if (keepV.has(v)) throw new Error('narrow: flap is attached beyond the crease');
  // Nothing of another half-page may lie between the flap's layers.
  for (const g of allFaces()) if (!moved.includes(g) && moved.some(m => overlap(S, g, m) && levels[g] > levels[m]))
    { const q = faceCentroid(S, g); const stack = allFaces().filter(f => { const P = faces[f].map(v => S[v]); let sg = 0; for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(q, P[i])); if (Math.abs(c) < 1e-9 || (sg && Math.sign(c) !== sg)) return false; sg = Math.sign(c); } return true; })
        .sort((a, b) => levels[b] - levels[a]).map(f => `${f}:${faceOct[f]}${PART[f]}@${levels[f]}${moved.includes(f) ? '*' : ''}`);
      throw new Error(`narrow: face ${g} (${faceOct[g]}${PART[g]}) lies inside the flap of octant ${oi}; stack at ${q.map(x => x.toFixed(3))}: ${stack.join(' ')}`); }
  const pb = add(C, D);
  return { list, pa: C, pb, angle: valleyAngle(S, list, C, pb, 180), moved, oi };
}
function narrowPair(st, dur) {
  const pair = [spineStack(-1)[0].oi, spineStack(1)[0].oi];
  const ops = pair.map(narrowOp);
  let T = S; ops.forEach(o => { T = applyHinge(T, o.list, o.pa, o.pb, o.angle * DEG); });
  T = flatten(T);
  const save = levels; let lv = levels;
  ops.forEach(o => { levels = lv; lv = stackFold(T, o.moved); });
  levels = save;
  hingeKF(st, ops.map(({ list, pa, pb, angle }) => ({ list, pa, pb, angle })), { kf: { duration: dur }, levels: lv });
  pair.forEach(oi => narrowed.add(oi));
}
// A plain face in front: the under parts of two half-pages joined along a diagonal.
const plainExposed = () => {
  const R = spineStack(1)[0], L = spineStack(-1)[0];
  return !!(R && L && R.k === 'B' && L.k === 'B' && OCTANTS[R.oi][1] === OCTANTS[L.oi][1] && !narrowed.has(R.oi));
};
const balanced = () => spineStack(1).length === spineStack(-1).length;
const PREF_PAGES = [{ pages: 1 }, { turn: true }, { turn: true, pages: 1 }, { pages: -1 }, { turn: true, pages: -1 }];

/* ---------------- STEP 8 — show a plain face ---------------- */
{
  const st = step({
    title: 'Turn a flap on each side to show plain faces',
    instruction: 'Turn the top right layer over to the left like a page. Turn the model over and do the same on the back. Front and back are now plain diamonds, with two layers on each side.',
    camera: cam([0.45, -1.5, 1.8], [0, -0.12, 0.1]), fullLift: true,
  });
  doMoves(st, planMoves(plainExposed, PREF_PAGES), 1.0, 1.0);
  turnOverKF(st, { kf: { duration: 1.0 } });
  doMoves(st, planMoves(() => plainExposed() && balanced(), [{ pages: 1 }, { pages: -1 }]), 1.0, 1.0);
  if (!balanced()) throw new Error('step 8: the layers are not balanced');
}
/* ---------------- STEP 9 — narrow the lower point ---------------- */
{
  const st = step({
    title: 'Narrow the lower point',
    instruction: 'Fold the lower edges of the top layer in to the centre line, through all of that layer. The long lower point becomes narrow.',
    camera: cam([0.45, -1.5, 1.8], [0, -0.12, 0.1]), fullLift: true,
  });
  narrowPair(st, 1.4);
}
/* ---------------- STEP 10 — narrow the other three sides ---------------- */
{
  const st = step({
    title: 'Narrow the other three sides',
    instruction: 'Turn over and narrow the back the same way. Then turn one layer over like a page to find the next plain face and narrow it; turn over and do the same on the back, so all four sides are narrow.',
    camera: cam([0.45, -1.5, 1.8], [0, -0.12, 0.1]), fullLift: true,
  });
  const PREF = [{ turn: true }, { pages: 1 }, { turn: true, pages: 1 }, { pages: -1 }, { turn: true, pages: -1 }];
  for (let n = 0; n < 3; n++) {
    doMoves(st, planMoves(plainExposed, PREF), 1.0, 0.9);
    narrowPair(st, 1.1);
  }
  if (!balanced()) throw new Error('step 10: the layers are not balanced');
}

/* ---------------- STEP 11 — cut the long points, turn the model around ---------------- */
{
  const cutLen = slitEdges.reduce((acc, [a, b]) => acc + Math.hypot(coords[a][0] - coords[b][0], coords[a][1] - coords[b][1]), 0);
  if (Math.abs(cutLen - 8 * (1 - SLIT) * R2) > 1e-9) throw new Error(`cut edges have total length ${cutLen}`);
  // Until now both copies of each corner went everywhere together.
  for (const c in CORNER) allStates.forEach((T, si) => {
    if (len(sub(T[V['C_' + c]], T[V['C_' + c + '2']])) > 1e-9) throw new Error(`corner ${c} copies part in state ${si}`);
  });
  const st = step({
    title: 'Cut the long points in two',
    instruction: 'With scissors, cut each of the four long lower points in half lengthwise, along the centre line, up to the middle of the model. That makes eight legs. Turn the model around so the legs point away from you.',
    camera: cam([0.45, -1.7, 2.0], [0, 0, 0.05]), fullLift: true,
  });
  st.creases = slitEdges.map(([a, b]) => ({ edge: [a, b], type: 'S' }));
  st.cuts = slitEdges.map(e => e.slice());
  const all = S.map((_, i) => i);
  hingeKF(st, [{ list: all, pa: [0, 0, 0], pb: [0, 0, 1], angle: 180 }], { kf: { duration: 1.6 } });
}

/* ---------------- legs ---------------- */
// After the turn the legs point +y from the hips (y = 0) to the tips (the corners).
// Each leg is one octant's half of a long point: fold its end out to the side over a
// crease from the centre line, so it leaves at `theta` degrees from +y. Legs fold top
// layer first, each crease starting further out than the last, so no folded leg covers the next.
const LEG_THETA = [140, 106, 74, 42];
const legDone = new Map();               // oi -> { list, a, b } (moved vertices, crease ends)
// First crease start on the centre line, spacing between crease starts, and the least
// distance from a crease to the leg's existing vertices (tiny faces bend in interpolation).
// The last pair starts further out: after the turnover it lies under pair 3, and bending
// down at a crease beyond pair 3's would let pair 3 dip through it where they overlap.
const LEG_START = 0.015, LEG_GAP = [0.015, 0.015, 0.037], LEG_CLEAR = 0.008;
// Width of the strip next to each leg crease that may bend steeply (see settleCorners).
const RAMP = 0.03;
// The strip of a leg next to its crease that may bend up steeply (see settleCorners): a
// line RAMP out from the crease, parallel to it, splits each leg face it crosses, for
// drawing only (renderSplits: the crease pattern and the fold geometry are untouched).
// Faces wholly inside the strip are ramp faces; a split face's piece on the crease side is
// a ramp piece.
function rampSplit(moved, A, D) {
  const sd = Math.sign(cross2(D, sub2(S[moved.map(f => faces[f]).flat().find(v => Math.abs(cross2(D, sub2(S[v], A))) > 1e-6)], A)));
  for (let r = RAMP; ; r += 0.001) {
    const dist = v => cross2(D, sub2(S[v], A)) * sd - r;        // < 0: on the crease side
    if (moved.some(f => faces[f].some(v => Math.abs(dist(v)) < 1e-6))) continue;
    for (const f of moved) {
      const fv = faces[f], ds = fv.map(dist);
      if (ds.every(x => x < 0)) { RAMP_FACES.add(f); continue; }
      if (ds.every(x => x > 0)) continue;
      const cut = [];
      for (let i = 0; i < fv.length; i++) { const j = (i + 1) % fv.length; if ((ds[i] < 0) !== (ds[j] < 0)) cut.push(i, Math.round(ds[i] / (ds[i] - ds[j]) * 1e7) / 1e7); }
      SPLITS.push([f, ...cut]);
      RAMP_PIECE.set(f, ds[(cut[0] + 1) % fv.length] < 0 ? 0 : 1);   // piece 0 runs from the first cut's far end
    }
    return;
  }
}
const legNext = { 1: LEG_START, '-1': LEG_START };
const legYIn = {};
function topLeg(side) {
  const q = [side * 0.02, 0.06];
  let best = null;
  allFaces().forEach(f => {
    if (legDone.has(faceOct[f])) return;
    const P = faces[f].map(v => S[v]);
    let sg = 0;
    for (let i = 0; i < P.length; i++) { const c = cross2(sub2(P[(i + 1) % P.length], P[i]), sub2(q, P[i])); if (Math.abs(c) < 1e-9 || (sg && Math.sign(c) !== sg)) return; sg = Math.sign(c); }
    if (!best || levels[f] > levels[best]) best = f;
  });
  if (best === null) throw new Error('topLeg: no leg left on side ' + side);
  return faceOct[best];
}
function legOp(oi, side, theta) {
  const phi = theta / 2 * DEG, D = [side * Math.sin(phi), Math.cos(phi), 0];
  // Keep the crease clear of the leg's existing vertices (tiny faces bend in interpolation).
  const pts = vertsOf(octFaces(oi)).map(v => S[v]).filter(p => p[1] > -1e-6);
  let yIn = legNext[side];
  const fresh = !EXTRA.some(c => c.name === 'leg' + oi);
  if (fresh) for (let k = 0; k < 60; k++) {
    const A0 = [0, yIn];
    if (pts.every(p => Math.abs(cross2(D, sub2(p, A0))) > LEG_CLEAR)) break;
    yIn += 0.002;
  }
  if (!fresh) yIn = EXTRA.find(c => c.name === 'leg' + oi).yIn;
  const A = [0, yIn, 0];
  legYIn[oi] = yIn;
  requireCut('leg' + oi, oi, A, D, [oi]);
  const crease = labels.map((l, v) => (l.startsWith(`leg${oi}_`) ? v : -1)).filter(v => v >= 0);
  const on = p => Math.abs(cross2(D, sub2(p, A))) < 1e-7;
  if (!crease.every(v => on(S[v]))) throw new Error(`leg ${oi}: crease vertices off the line`);
  const sideOf = p => Math.sign(cross2(D, sub2(p, A)));
  const ts = sideOf(S[vOf(oi, 'C')]);
  const moved = octFaces(oi).filter(f => {
    const sides = faces[f].filter(v => !on(S[v])).map(v => sideOf(S[v]));
    if (sides.includes(ts) && sides.includes(-ts)) throw new Error(`leg ${oi}: face ${f} straddles the crease`);
    return sides.includes(ts);
  });
  const list = vertsOf(moved).filter(v => !on(S[v]));
  const keepV = new Set(vertsOf(allFaces().filter(f => !moved.includes(f))));
  for (const v of list) if (keepV.has(v)) throw new Error(`leg ${oi}: the leg is attached beyond its crease (vertex ${labels[v]})`);
  rampSplit(moved, A, D);
  for (const g of allFaces()) if (!moved.includes(g) && moved.some(m => overlap(S, g, m) && levels[g] > levels[m]))
    throw new Error(`leg ${oi}: face ${g} (${faceOct[g]} ${PART[g]}) lies on top of the leg`);
  const ys = crease.map(v => S[v][1]);
  // The next crease (steeper) only has to start past this one on the centre line: from
  // there the two lines fan apart, so the next leg's moving part stays clear of this one.
  legNext[side] = Math.min(...ys) + (LEG_GAP[Math.floor(legDone.size / 2)] ?? 0);
  const ends = crease.slice().sort((u, w) => dot(S[u], D) - dot(S[w], D));
  const a = ends[0], b = ends.at(-1);
  return { oi, list, moved, a, b, angle: valleyAngle(S, list, S[a], S[b], 180) };
}
// One leg, then its partner on the other side (both come off the same corner of the
// cut, so folding them together would pass one through the other while they stand up).
function foldLegPair(st, rank, dur) {
  for (const side of [1, -1]) {
    const o = legOp(topLeg(side), side, LEG_THETA[rank]);
    const T = flatten(applyHinge(S, o.list, S[o.a], S[o.b], o.angle * DEG));
    hingeKF(st, [{ list: o.list, a: o.a, b: o.b, angle: o.angle }], { kf: { duration: dur / 2 }, levels: stackFold(T, o.moved) });
    legDone.set(o.oi, o);
    LEGS.push({ faces: o.moved, A: S[o.a].slice(0, 2), B: S[o.b].slice(0, 2), from: SETTLE.length - 1, rank });
    if (process.env.LEGS) console.log(`pair ${rank + 1} leg ${o.oi}: crease starts ${legYIn[o.oi].toFixed(3)} along the body`);
  }
}
const LEG_CAM = cam([0.5, -1.9, 2.3], [0, 0.05, 0.05]);
/* ---------------- STEP 12 — fold out the first pair of legs ---------------- */
{
  const st = step({
    title: 'Fold out the first pair of legs',
    instruction: 'Fold the top leg on each side out and away from the centre, along a slanted crease near its base.',
    camera: LEG_CAM, fullLift: true,
  });
  foldLegPair(st, 0, 1.4);
}
/* ---------------- STEP 13 — the other legs ---------------- */
{
  const st = step({
    title: 'Fold out the other legs',
    instruction: 'Fold out the next leg on each side the same way, each a little further from the body and at a wider angle, until all eight legs are out.',
    camera: LEG_CAM, fullLift: true,
  });
  for (let r = 1; r < 4; r++) foldLegPair(st, r, 1.1);
}
// The crease for the tail tuck (step 15), made while the model is still flat: straight
// across the abdomen, BUTT_CUT from its point.
const BUTT_CUT = 0.2;
const BUTT_Y = S[V.O][1] + BUTT_CUT;
requireCut('butt', faceOct[allFaces().find(f => faces[f].includes(V.O))], [0, BUTT_Y, 0], [1, 0, 0]);
/* ---------------- STEP 14 — turn over, stand it on its legs ---------------- */
{
  const st = step({
    title: 'Turn over and shape',
    instruction: 'Turn the spider over. Bend each leg down a little at its crease so the body stands off the table.',
    camera: cam([0.6, -2.0, 1.7], [0, 0.05, 0.08]), fullLift: true,
  });
  turnOverKF(st, { kf: { duration: 1.2 } });
  const H = 0.09;
  const all = S.map((_, i) => i);
  const ops = [{ list: all, translate: [0, 0, H] }];
  for (const o of legDone.values()) {
    const A = S[o.a], k = norm(sub(S[o.b], A));
    const reach = Math.max(...o.list.map(v => { const w = sub(S[v], A); return len(sub(w, mul(k, dot(w, k)))); }));
    const deg = Math.asin(H / reach) / DEG;
    const c0 = mul(o.list.reduce((acc, v) => add(acc, S[v]), [0, 0, 0]), 1 / o.list.length);
    const down = rotate(c0, A, k, 5 * DEG)[2] < c0[2] ? 1 : -1;
    ops.push({ list: o.list, a: o.a, b: o.b, angle: down * deg });
  }
  hingeKF(st, ops, { kf: { duration: 1.6 }, levels: levels.slice() });
}

/* ---------------- STEP 15 — tuck the tail under ---------------- */
{
  const st = step({
    title: 'Tuck the tail under',
    instruction: 'Pick the spider up. Fold the pointed end of the body down and under, flat against the underside, so the back of the spider is blunt. Set it back on its legs.',
    camera: cam([0.9, -1.9, 1.2], [0, -0.3, 0.08]), fullLift: true,
  });
  const crease = labels.map((l, v) => (l.startsWith('butt_') ? v : -1)).filter(v => v >= 0);
  // In the standing pose the abdomen is still flat, so the tip is everything past the crease.
  const along = v => S[v][1] - S[crease[0]][1];
  const list = S.map((_, v) => v).filter(v => !crease.includes(v) && along(v) < -1e-7);
  if (list.length !== 1 || list[0] !== V.O) throw new Error('tail tuck: expected only the point past the crease, got ' + list.map(v => labels[v]));
  const tip = allFaces().filter(f => faces[f].includes(V.O));
  const xs = crease.map(v => S[v][0]);
  const a = crease[xs.indexOf(Math.min(...xs))], b = crease[xs.indexOf(Math.max(...xs))];
  const k = norm(sub(S[b], S[a]));
  const down = rotate(S[V.O], S[a], k, 90 * DEG)[2] < S[V.O][2] ? 1 : -1;
  // Under the body: the tip's lowest layer ends up just below everything it now lies under,
  // the rest below it in reverse order (the fold turns the tip's stack upside down).
  const T = applyHinge(S, list, S[a], S[b], down * 180 * DEG);
  const tipSet = new Set(tip);
  let base = Infinity;
  for (const f of allFaces()) if (!tipSet.has(f) && tip.some(m => overlap(T, f, m))) base = Math.min(base, levels[f]);
  const minM = Math.min(...tip.map(f => levels[f]));
  const lv = levels.slice();
  for (const f of tip) lv[f] = base - 1 - (levels[f] - minM);
  // The point is longer than the body stands off the table: pick the spider up first, so
  // the point swings clear of the table, and set it back down after.
  const all = S.map((_, i) => i), UP = 0.16;
  hingeKF(st, [{ list: all, translate: [0, 0, UP] }], { kf: { duration: 0.6 }, levels: levels.slice() });
  hingeKF(st, [{ list, a, b, angle: down * 180 }], { kf: { duration: 1.6, rigid: true }, levels: lv });
  hingeKF(st, [{ list: all, translate: [0, 0, -UP] }], { kf: { duration: 0.6 }, levels: levels.slice() });
}

/* ---------------- checks ---------------- */
function exposedColors(T, lv, label) {
  const up = [], down = [];
  faces.forEach((_, f) => {
    const others = faces.map((_, g) => g).filter(g => g !== f && overlap(T, f, g));
    if (others.every(g => lv[g] < lv[f])) up.push(f);
    if (others.every(g => lv[g] > lv[f])) down.push(f);
  });
  const bad = [...up.filter(f => faceNormal(T, f)[2] <= 0), ...down.filter(f => faceNormal(T, f)[2] >= 0)];
  console.log(`${label}: ${up.length} faces visible from above, ${down.length} from below -> ${bad.length ? 'WRONG COLOR on faces ' + bad.join(',') : 'all colored side out'}`);
}

const rest = edges.map(([a, b]) => len(sub(flat[a], flat[b])));
let worst = 0;
allStates.forEach((T, si) => edges.forEach(([a, b], e) => {
  const r = Math.abs(len(sub(T[a], T[b])) - rest[e]) / rest[e];
  worst = Math.max(worst, r);
  if (r > 1e-6) console.warn(`state ${si}: edge ${labels[a]}-${labels[b]} off by ${(r * 100).toFixed(4)}%`);
}));
console.log(`states: ${allStates.length}, worst edge error in keyframes: ${(worst * 100).toExponential(2)}%`);
console.log('final extents:', ['x', 'y', 'z'].map((n, k) => `${n} ${Math.min(...S.map(p => p[k])).toFixed(3)}..${Math.max(...S.map(p => p[k])).toFixed(3)}`).join('  '));

if (process.env.DUMP) fs.writeFileSync(process.env.DUMP, JSON.stringify({ faces, labels, states: allStates, stepStart: STEP_START }));
/* ---------------- crease assignment from the folding sequence ---------------- */
const assign = edges.map((e, i) => (edgeFaces[i].length === 1 ? (inside(e) ? 'C' : 'B') : 'F'));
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
  // The piece of the diagonal O-X_TR at O (later creases may split it).
  const onOX = v => Math.abs(coords[v][0] * coords[V.X_TR][1] - coords[v][1] * coords[V.X_TR][0]) < 1e-9 && coords[v][0] * coords[V.X_TR][0] + coords[v][1] * coords[V.X_TR][1] > 0;
  const diag = edges.findIndex(([a, b]) => (a === V.O && onOX(b)) || (b === V.O && onOX(a)));
  if (diag < 0) throw new Error('no diagonal edge at O');
  const ref = sgn(allStates[1], diag);
  allStates.forEach(T => edges.forEach((_, e) => {
    if (assign[e] !== 'F') return;
    const s = sgn(T, e);
    if (s) assign[e] = s === ref ? 'V' : 'M';
  }));
}

settleCorners(SETTLE, faces, edges, edgeFaces, RAMP_FACES, faceNormal, renderPieces(faces, SPLITS), RAMP_PIECE, LEGS);
return { coords, labels, faces, edges, assign, steps, nV, nF, SPLITS };
} // run

/* ---------------- corner levels ----------------
   The engine draws each face at one level (one layer gap per level). A face that lies over
   a thick stack at one end and over little at the other is then drawn high all along, and
   a crease joining it to a face low in the stack gapes: a leg folded out over the legs
   before it hung a whole stack's thickness above its own base. Real paper tilts and bends
   instead and rests on what is under it. So each face corner gets its own level (the
   engine draws a face's corners at their levels: the face tilts a little):
   - any two overlapping faces stay at least one level apart at every point where they
     overlap (levels are linear over each triangle, so checking the corners of each
     overlap of two triangles is enough), in their given order;
   - a face tilts at most MAX_TILT (true scale: one level is one paper thickness), the
     strip next to a leg crease (RAMP) up to RAMP_TILT: the paper bends up there;
   - within that: the two sides of every crease are as close as the layers really between
     them allow (sum of the gaps), and then everything as low as it can rest.
   Solved as a linear program for each flat keyframe state from SETTLE_FROM on; a state
   that is not flat keeps the corner levels of the one before (a face turned over takes
   them negated: they turn with it). Written to the keyframes as kf.corners. */
// The pieces each face is drawn in (as the engine builds them from renderSplits): corner
// lists per face (its vertices, then the two ends of its split, if any, as extra points on
// its edges) and polygons as indices into that list.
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
function settleCorners(recs, faces, edges, edgeFaces, rampFaces, faceNormal, pieces, rampPiece, LEGS) {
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
  let prev = new Float64Array(nC), prevT = null;
  for (const [ri, rec] of recs.entries()) {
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
    if (free.some(x => x)) d = solveCorners(T, rec.levels, flat, free, d, all, LEGS_UP_STEPS.has(rec.step) ? LEGS.filter(l => l.from <= ri) : []);
    const out = [];
    faces.forEach((fv, f) => {
      const [c0, c1] = ends(f), c = [];
      for (let q = c0; q < c1; q++) c.push(Math.round(d[q] * 100) / 100 || 0);
      if (c.some(x => x !== 0)) out.push([f, ...c]);
    });
    rec.kf.corners = out;
    prev = d; prevT = T;
  }
  function solveCorners(T, L, flat, free, keep, all, legs = []) {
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
    const legOf = new Map();
    legs = legs.filter(l => l.faces.every(f => free[f]));
    legs.forEach((l, i) => l.faces.forEach(f => legOf.set(f, i)));
    const lp = ['Minimize', ' obj: ' + ties.map((_, k) => `t${k}`).join(' + ') + ' + ' + allIdx(nC).map(c => `${GRAVITY} h${c}`).join(' + '), 'Subject To'];
    const term = (w, c) => `${w >= 0 ? '+' : '-'} ${Math.abs(w).toFixed(9)} h${c}`;
    let r = 0;
    for (let i = 0; i < tri.length; i++) for (let j = i + 1; j < tri.length; j++) {
      const A = tri[i], B = tri[j];
      if (A.f === B.f || L[A.f] === L[B.f] || !flat[A.f] || !flat[B.f] || !free[A.f] && !free[B.f]) continue;
      if (A.x0 >= B.x1 || B.x0 >= A.x1 || A.y0 >= B.y1 || B.y0 >= A.y1) continue;
      let poly = A.p;
      for (let k = 0; k < 3 && poly.length; k++) poly = clip(poly, B.p[k], B.p[(k + 1) % 3]);
      if (poly.length < 3) continue;
      let ar = 0; for (let k = 0; k < poly.length; k++) ar += cross2(poly[k], poly[(k + 1) % poly.length]);
      if (Math.abs(ar) / 2 < 1e-9) continue;
      const [U, D] = L[A.f] > L[B.f] ? [A, B] : [B, A];
      if (legOf.has(U.f) && legOf.has(D.f) && legOf.get(U.f) !== legOf.get(D.f) && [U, D].some(X => legs[legOf.get(X.f)].rank in LEG_SET)) continue;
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
      if (legOf.has(f)) return;                 // a leg's plane (below) holds its faces flat
      const K = rampFaces.has(f) || rampPiece.get(f) === k ? kR : kT;
      for (let i = 0; i < pg.length; i++) for (let j = i + 1; j < pg.length; j++) {
        const a = off[f] + pg[i], b = off[f] + pg[j];
        const m = (K * Math.hypot(pos[a][0] - pos[b][0], pos[a][1] - pos[b][1])).toFixed(6);
        lp.push(` sa${s}: h${a} - h${b} <= ${m}`, ` sb${s++}: h${b} - h${a} <= ${m}`);
      }
    }));
    // each leg tilts as one: every layer of it a plane, height = b0 + b1 * (along the crease)
    // + s * (out from it), each layer its own b0 (the layers lie on each other), b1 and s >= 0 shared
    legs.forEach((l, i) => {
      const D = sub2(l.B, l.A), dl = Math.hypot(...D), u = [D[0] / dl, D[1] / dl];
      l.faces.forEach(f => { const [c0, c1] = ends(f); for (let c = c0; c < c1; c++) {
        const w = sub2(pos[c], l.A), t = u[0] * w[0] + u[1] * w[1], dd = Math.abs(cross2(u, w));
        lp.push(` lg${i}_${c}: h${c} - lb${f} ${t >= 0 ? '-' : '+'} ${Math.abs(t).toFixed(9)} lt${i} - ${dd.toFixed(9)} ls${i} = 0`);
      } });
    });
    const floor = Math.min(...L) - (all ? 0 : 50);
    const bounds = [];
    faces.forEach((fv, f) => { const [c0, c1] = ends(f); for (let c = c0; c < c1; c++) bounds.push(free[f] ? ` h${c} >= ${floor}` : ` h${c} = ${L[f] + keep[c]}`); });
    legs.forEach((l, i) => { bounds.push(l.rank in LEG_SET ? ` ls${i} = ${(Math.tan(LEG_SET[l.rank] * DEG) / LAYER).toFixed(6)}` : ` ls${i} >= 0`); bounds.push(` lt${i} free`); l.faces.forEach(f => bounds.push(` lb${f} free`)); });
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

let RUN;
for (let pass = 1; ; pass++) {
  try { RUN = run(); break; } catch (e) {
    if (!(e instanceof Restart)) throw e;
    console.log(`pass ${pass}: added crease "${e.message}", recomputing`);
    if (pass > 20) throw new Error('too many passes');
  }
}
const { coords, labels, faces, edges, assign, steps, nV, nF, SPLITS } = RUN;
/* ---------------- emit ---------------- */
const model = {
  name: 'Spider',
  liftEase: true,
  creasePattern: {
    file_spec: 1.1,
    file_creator: 'origami/authoring/spider.mjs',
    frame_classes: ['creasePattern'],
    vertices_coords: coords.map(p => p.map(round)),
    vertices_labels: labels,
    faces_vertices: faces,
    edges_vertices: edges,
    edges_assignment: assign,
  },
  renderSplits: SPLITS,
  steps: steps.map(({ result, ...s }) => s),
};
const json = JSON.stringify(model);
const block = `MODELS.spider = ${json};`;
let html = fs.readFileSync(HTML, 'utf8');
const B = '/* BEGIN GENERATED MODEL: spider — written by authoring/spider.mjs; edit that script, not this block */';
const E = '/* END GENERATED MODEL: spider */';
if (html.indexOf(B) < 0) {
  const birdEnd = '/* END GENERATED MODEL: flappingBird */';
  const k = html.indexOf(birdEnd);
  if (k < 0) throw new Error('bird markers not found in index.html');
  html = html.slice(0, k + birdEnd.length) + '\n' + B + '\n' + E + html.slice(k + birdEnd.length);
}
const i0 = html.indexOf(B), i1 = html.indexOf(E);
fs.writeFileSync(HTML, html.slice(0, i0 + B.length) + '\n' + block + '\n' + html.slice(i1));
console.log(`wrote ${json.length} bytes of model data (${nV} vertices, ${edges.length} edges, ${nF} faces, ${steps.length} steps)`);
