# The question

Johnson asks (Johnson 2008), *The question is, does it yield a geodesic?* Here the step, attributed to Hempel and sharpened by Johnson, replaces the current curve by a disjoint, nonisotopic essential curve minimizing geometric intersection with the target. Once their distance is at most two, one takes a shortest path to the target. We address that specific rule, not arbitrary surgery paths or tight geodesics.

# Exact ribbon encoding

Use n crossings labeled 0,...,n-1. Oriented a walks crossings in increasing order cyclically; oriented z walks the specified cyclic list p. At crossing i the darts are 4i+0=a+, 4i+1=z+, 4i+2=a-, 4i+3=z-. Their positive cyclic order is 0,1,2,3 for sign bit0, and the reverse for sign bit1. The edge involution twins each positive dart with the corresponding negative dart at the next crossing along its curve. Facial successor is rotation(twin(d)). List face polygons in increasing order of their smallest unvisited dart. An arc in a face is \[face, input boundary dart, output boundary dart\]. The ordered arc lists below cross through twin z darts for a-neighbors and through twin a darts for z-neighbors. Thicken the connected ribbon graph and cap every boundary component by a disk. With n=25, the face lengths are 4 (21 times), 8 (twice), so genus is 2. There are no bigon faces, hence a,z are in minimal position, and they fill.

# Why the spine and cut tests are exact

Cut the surface along a. The z-arcs partition the resulting surface into the listed face disks; their dual X (one vertex per disk and an edge across each z-arc) is a spine. One can contract face regions to their dual stars and use the strips across z-arcs; equivalently the surface with boundary is a regular neighborhood of X. Every essential curve disjoint from a has at least girth(X) geometric intersections with z. To see the geometric rather than drawn count, put the curve in minimal position with z while retaining disjointness from a: an innermost c,z bigon with any a-arcs inside contains an a,z bigon, since all a-arcs entering it have both endpoints on the z-side, a contradiction. So c,z bigon eliminations are possible in S minus a. Passing to the spine maps a curve with k intersections to a nontrivial cyclic edge walk with $\le$k edges. It is nontrivial in S minus a because it is essential in S. Conversely a shortest simple spine circuit gives a simple closed curve in the surface, and is essential there and in the original closed surface since cutting along an essential a gives incompressible subsurfaces. Its spine length is the drawn number of z crossings, so this attains the girth lower bound. If a geometric minimizer attains girth, its cyclic edge walk is a shortest circuit (a nontrivial closed reduced walk of girth length must be simple). Regular-neighborhood free homotopy then identifies its curve class with that embedded chord circuit (free homotopy for essential simple curves implies isotopy). Hence enumerating girth circuits covers ALL ties.

To check separately whether b,z fill, draw b’s simple spine circuit as one chord in every visited face. Cut these disks at those chords, giving one or two pieces per face; then glue across a-edges only. Along each such edge endpoints are on z and distinct from b’s crossing points, so gluing uses pairwise disjoint intervals on piece boundaries. The resulting components are regular neighborhoods of the finite gluing graph (piece nodes, paired a-edge bonds); each is a disk iff the corresponding graph component is a tree. This tests filling, and because b is a girth circuit, the geometric intersection equals the number drawn, so there is no reducible bigon.

# Greedy calculations

First pair a,z: with all signs zero and the following cyclic order:

    [0,5,10,3,8,1,6,11,4,9,2,7,12,
     20,15,23,18,13,21,16,24,19,14,22,17].

The dual spine after suppression of degree-2 vertices is four parallel strands of lengths 4,6,7,8 between two degree-4 vertices, so unique shortest circuit length10 (the 4 and 6 strands). With $b_1$ drawn that way it fills with z: cut graph component vertex-edge pairs (3,2) three times, (4,3) three times, (6,5) twice.

Relabel intersections along $b_1$ by 0,...,9 in travel order; resulting p=\[1,9,2,0,3,6,4,7,5,8\], signs all zero. The spine now has four parallel strands with lengths 2,2,3,3, unique shortest circuit length4. Its $b_2$,z cut graph has two components (6,5),(6,5), so also fills.

Relabel along $b_2$ by 0,...,3; p=\[0,3,1,2\], signs mask 9 (bits0,3 set); two octagonal faces. Spine is two connecting edges and one loop at each endpoint, with all four core edges length1. Both shortest choices $b_3$ have i($b_3$,z)=1 and cut graph a single component (3,4), which is not a tree. Thus each is distance exactly2 from z, whereas $b_1$,$b_2$ fill with z and the algorithm does not stop there. Every legal greedy path is of length 3+2=5.

# Four-step competitor

The two explicit chord lists on the initial 25-crossing pattern (C across z, D across a) are:

    C = [[4,33,11], [6,37,15], [8,41,19], [2,45,97], [22,79,93],
         [21,75,89], [20,71,85], [18,67,81], [16,63,77], [14,59,73],
         [0,55,7]]
    D = [[1,6,20], [11,26,40], [8,46,12], [9,18,32], [4,38,4],
         [5,10,24], [12,30,44], [2,50,76], [16,82,56], [17,62,88],
         [21,94,68], [0,74,0]]

They cross exactly four times (their chords alternate in just four face polygons). In travel order along C, the cyclic D-order is \[1,0,3,2\] and sign mask12 (bits2,3 set); the associated ribbon graph has four boundary components. Their connected union regular neighborhood has Euler characteristic -4; its complement in the genus-two surface has total Euler characteristic -2-(-4)=2, with four boundary components. Hence some complementary component is not a disk. It contains an ambient-essential loop E: if a noncontractible-in-component simple loop bounded a disk in the entire surface, that disk would either miss the connected $C\cup D$ and be contained in the complementary component, a contradiction, or contain the entire $C\cup D$, impossible since C and D are essential. Thus a,C,E,D,z gives distance $\le$<!-- -->4. This uses the displayed drawn intersections only, not a claim that C,D have minimal intersection.

The girths $10,4,1$ are strictly below the current intersection numbers $25,10,4$, so none of the minimizing curves is isotopic to the current curve. Likewise the competitor curves have drawn intersection counts $11$ and $12$ with the respective opposite endpoints, below the initial geometric count $25$, so they are genuine neighbors at the two ends. An intermediate coincidence could only shorten the competing route.

# Related Work

Tang’s thesis (Tang 2013) uses Hempel’s greedy recipe to bound distance. The Warwick catalogue record was checked, but its full text was not available there for priority comparison. Targeted searches did not locate the same all-ties counterexample; no claim of exhaustive priority is made. The companion `verify.js` recomputes the finite tables without a curve-graph oracle or a random search.

# AI Usage

An OpenAI research agent searched signed rotation systems, isolated the 25-crossing example and derived the spine, cut and competing-path certificates.

# AI Reviewers

A separate OpenAI research agent independently replayed and reconstructed the gluing, checked the signed competitor ribbon graph and essentiality argument, and verified that the two shortest final circuits exhaust the ties.





Johnson, Jesse. 2008. “Algorithms to Find Geodesics in the Curve Complex.” <https://ldtopology.wordpress.com/2008/01/16/algorithms-to-find-geodesics-in-the-curve-complex/>.





Tang, Robert. 2013. “Covering Maps and Hulls in the Curve Complex.” PhD thesis, University of Warwick. <https://wrap.warwick.ac.uk/id/eprint/57738/>.




