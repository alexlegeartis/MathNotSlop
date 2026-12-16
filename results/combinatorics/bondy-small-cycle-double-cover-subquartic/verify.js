"use strict";

/*
 * Exact local replacement certificate for Bondy's bound in maximum degree 4.
 * Node.js: node verify.js
 *
 * A port is an exterior edge with its endpoint in the gadget. The replacement
 * has two vertices u,v joined by one edge, with ports in groups left/right.
 * No input graph, third-party dependency, solver, random sample, or floating
 * approximation is used. All integers are at most 3^12 and the only bitsets
 * for vertices are on at most eight vertices.
 */

function requireTrue(value, message) { if (!value) throw new Error(message); }

// Each port appears twice in the local paths. The two cross transitions use
// the shared uv edge; there is no pairing of a port with itself.
function portSignatures(left, right) {
  function inside(group, ends) {
    const remaining = Object.fromEntries(group.map(p => [p, 2]));
    for (const p of ends) --remaining[p];
    const pairs = [];
    for (let i = 0; i < group.length; ++i)
      for (let j = i + 1; j < group.length; ++j) pairs.push([group[i], group[j]]);
    function build(i, pathPairs) {
      if (i === pairs.length) {
        if (Object.values(remaining).every(x => x === 0)) return [pathPairs];
        return [];
      }
      const [a, b] = pairs[i], limit = Math.min(remaining[a], remaining[b]);
      const ans = [];
      for (let n = 0; n <= limit; ++n) {
        remaining[a] -= n; remaining[b] -= n;
        ans.push(...build(i + 1, pathPairs.concat(Array(n).fill(pairs[i]))));
        remaining[a] += n; remaining[b] += n;
      }
      return ans;
    }
    return build(0, []);
  }
  const crossPairs = left.flatMap(a => right.map(b => [a, b]));
  const ans = [];
  for (let i = 0; i < crossPairs.length; ++i) for (let j = i; j < crossPairs.length; ++j) {
    const [a, b] = crossPairs[i], [c, d] = crossPairs[j];
    for (const U of inside(left, [a, c])) for (const V of inside(right, [b, d])) {
      const pairs = U.concat(V, [crossPairs[i], crossPairs[j]]);
      // A common cycle avoiding uv may have one left and one right path.
      function bundle(q, usedV, bonds) {
        if (q === U.length) { ans.push({pairs, bonds}); return; }
        bundle(q + 1, usedV, bonds);
        for (let k = 0; k < V.length; ++k) if (!(usedV & (1 << k)))
          bundle(q + 1, usedV | (1 << k), bonds.concat([[q, U.length + k]]));
      }
      bundle(0, 0, []);
    }
  }
  return ans;
}

function simpleInternalPathsAndCycles(n, edges) {
  const nb = Array.from({length: n}, () => []);
  edges.forEach(([a, b], i) => { nb[a].push([b, i]); nb[b].push([a, i]); });
  const paths = Array.from({length: n}, () => Array.from({length: n}, () => []));
  const cycleMasks = [];
  for (let start = 0; start < n; ++start) {
    function dfs(end, vertices, pathEdges, sequence) {
      paths[start][end].push([vertices, pathEdges]);
      for (const [x, i] of nb[end]) {
        if (!(vertices & (1 << x))) dfs(x, vertices | (1 << x), pathEdges | (1 << i), sequence.concat(x));
        else if (x === start && sequence.length >= 3 && sequence.every(v => v >= start) && sequence[1] < end)
          cycleMasks.push(pathEdges | (1 << i));
      }
    }
    dfs(start, 1 << start, 0, [start]);
  }
  return {paths, cycleMasks};
}

function verifyRows(name, n, edges, attachedAt, [left, right], budget, expected) {
  const {paths, cycleMasks} = simpleInternalPathsAndCycles(n, edges);
  const m = edges.length, pow = edges.map((_, i) => 3 ** i), allTwice = 3 ** m - 1;
  const digit = (code, i) => Math.floor(code / pow[i]) % 3;
  const bit = (mask, i) => (mask >>> i) & 1;
  const codePath = mask => pow.reduce((z, p, i) => z + p * bit(mask, i), 0);
  const residualCost = new Map([[0, 0]]);
  for (let k = 1; k <= budget; ++k)
    for (const [z, cost] of [...residualCost]) if (cost === k - 1)
      for (const mask of cycleMasks) {
        if (!pow.every((_, i) => digit(z, i) + bit(mask, i) <= 2)) continue;
        const next = z + codePath(mask);
        if (!residualCost.has(next)) residualCost.set(next, k);
      }
  function canRoute(pairs, sameCycle, splits) {
    const partner = Array(pairs.length).fill(-1), support = Array(pairs.length).fill(0);
    for (const [a, b] of sameCycle) { partner[a] = b; partner[b] = a; }
    const used = Array(m).fill(0);
    function dfs(j, code) {
      if (j === pairs.length) return (residualCost.get(allTwice - code) ?? Infinity) + splits <= budget;
      const [a, b] = pairs[j];
      for (const [vs, es] of paths[attachedAt[a]][attachedAt[b]]) {
        if (partner[j] >= 0 && partner[j] < j && (vs & support[partner[j]])) continue;
        if (!used.every((x, i) => x + bit(es, i) <= 2)) continue;
        support[j] = vs;
        for (let i = 0; i < m; ++i) used[i] += bit(es, i);
        if (dfs(j + 1, code + codePath(es))) return true;
        for (let i = 0; i < m; ++i) used[i] -= bit(es, i);
        support[j] = 0;
      }
      return false;
    }
    return dfs(0, 0);
  }
  let tested = 0;
  const signatures = portSignatures(left, right);
  for (const {pairs, bonds} of signatures) for (let outside = 0; outside < (1 << bonds.length); ++outside) {
    ++tested;
    /*
     * For original internal pairs ab and cd, outside arcs are ac,bd (or ad,bc).
     * Pairing along the outside arcs creates two, rather than one, global cycles.
     * Either of the other two inside matchings creates one cycle and requires
     * its two internal paths to be vertex-disjoint.
     */
    function rePair(t, chosen, sameCycle, splits) {
      if (splits > budget) return false;
      if (t === bonds.length) return canRoute(chosen, sameCycle, splits);
      const [x, y] = bonds[t], [a, b] = pairs[x];
      const c = pairs[y][bit(outside, t)], d = pairs[y][1 - bit(outside, t)];
      if (rePair(t + 1, chosen, sameCycle.concat([[x, y]]), splits)) return true;
      const split = chosen.slice(); split[x] = [a, c]; split[y] = [b, d];
      if (rePair(t + 1, split, sameCycle, splits + 1)) return true;
      const switchPairs = chosen.slice(); switchPairs[x] = [a, d]; switchPairs[y] = [b, c];
      return rePair(t + 1, switchPairs, sameCycle.concat([[x, y]]), splits);
    }
    requireTrue(rePair(0, pairs, [], 0), name + " uncovered signature " + JSON.stringify({pairs, bonds, outside}));
  }
  requireTrue(tested === expected, name + " unexpected signature count " + tested);
  console.log(name + ": " + tested + "/" + expected + ", extra cycles ≤ " + budget);
}

const diamond = [[0,1],[0,2],[0,3],[1,2],[1,3]];
const k4 = diamond.concat([[2,3]]);
const wheel = [[0,1],[0,2],[0,3],[0,4],[1,2],[2,3],[3,4],[4,1]];
const sun = [[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[1,5],[2,5]];
const horn = sun.concat([[3,6],[4,6],[5,6]]);
verifyRows("K4",             4, k4,      [0,1,2,3],     [[0,1],[2,3]],     2, 6);
verifyRows("W5 adjacent",    5, wheel,   [1,2,3,4],     [[0,1],[2,3]],     3, 6);
verifyRows("W5 opposite",    5, wheel,   [1,2,3,4],     [[0,2],[1,3]],     3, 6);
verifyRows("diamond",        4, diamond, [0,1,2,2,3,3], [[0,2,3],[1,4,5]], 2, 765);
verifyRows("3-sun",          6, sun,     [3,3,4,4,5,5], [[0,1,2],[3,4,5]], 4, 765);
verifyRows("3-sun + w (3)",  7, horn,    [3,4,5],       [[0,1],[2]],       5, 1);
verifyRows("3-sun + w (4)",  7, horn,    [3,4,5,6],     [[0,1],[2,3]],     5, 6);

function checkCDC(name, n, edges, cycles) {
  const key = ([a,b]) => Math.min(a,b) + ":" + Math.max(a,b);
  const count = new Map(edges.map(e => [key(e), 0]));
  for (const c of cycles) {
    requireTrue(c.length >= 3 && c.length === new Set(c).size, name + " not a simple cycle");
    for (let i = 0; i < c.length; ++i) {
      const e = key([c[i], c[(i+1)%c.length]]);
      requireTrue(count.has(e), name + " nonexistent edge " + e);
      count.set(e, count.get(e) + 1);
    }
  }
  requireTrue([...count.values()].every(x => x === 2) && cycles.length <= n-1, name + " wrong multiplicities or size");
  console.log(name + ": explicit " + cycles.length + "-cycle cover");
}
const k5Minus = k4.concat([[0,4],[1,4],[2,4]]);
const k5 = k5Minus.concat([[3,4]]);
const doubleHorn = horn.concat([[3,7],[4,7],[5,7]]);
checkCDC("K5-e", 5, k5Minus, [[0,1,3,2,4],[0,1,4,2,3],[0,2,1,3],[0,2,1,4]]);
checkCDC("K5", 5, k5, [[0,1,2,3,4],[0,1,2,3,4],[0,2,4,1,3],[0,2,4,1,3]]);
checkCDC("octahedron", 6, wheel.concat([[5,1],[5,2],[5,3],[5,4]]), [[0,1,2,3,5,4],[0,1,2,3,5,4],[0,2,5,1,4,3],[0,2,5,1,4,3]]);
checkCDC("3-sun + w,z (nonadjacent)", 8, doubleHorn, [[0,1,2,4,6,5,7,3],[0,1,2,4,7,5,6,3],[0,2,5,1,3,6,4],[0,2,5,1,3,7,4]]);
checkCDC("3-sun + w,z (adjacent)", 8, doubleHorn.concat([[6,7]]), [[0,1,3,6,7,5,2,4],[0,1,3,6,7,5,2,4],[0,2,1,5,6,4,7,3],[0,2,1,5,6,4,7,3]]);
