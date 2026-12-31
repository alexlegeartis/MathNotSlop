# Cubic voids in a centrally symmetric body: formalization report

Question: Edelsbrunner and Pach, Maximum Betti Numbers of Čech Complexes,
https://arxiv.org/pdf/2310.14801#page=2 (introduction). The preceding
paragraph asks for a fixed centrally symmetric convex body admitting
cubic void complexity by translation. The source note is SLOP
edelsbrunner-pach-centrally-symmetric-cubic-voids, revision
b8686af6b61832360890a8defcd80aa909639fab. This formalization is a
different construction, not a transcription of the note's paths.

## Exact scope

Void.edelsbrunner_pach (Main.lean) gives one compact convex body with
nonempty interior in the three-real-coordinate product, symmetric about
(0,-50,0). For EACH N >= 128 it gives N distinct translation vectors and
a bijection from the actual bounded connected components of their open
complement to Fin h, with N^3 <= 128 h and h <= N^3. The product norm has
the Euclidean topology and the same bounded sets. Cells X v denotes
{p | p-v in X}. There is one external mathematical premise below. No
external geometric or combinatorial construction is assumed.

## Geometric argument (checked)

Body: write r=2^(-n), D=r²-y-2rx. Intersect a bounding box with the
halfspaces for every n >= 0 and their reflections in (0,-50,0):
  D >= 0, z <= D, -z <= D + r^4 (x-r)/8,
  r |x-r+z-2| <= 8 (D+4-4z).
The last absolute value is represented by two linear inequalities.
Each plane D=0 supports a taper: z ranges from at least -r^4(x-r)/8
to at most zero. A second family of contacts lies near z=2. The point
of prescribing both families directly by inequalities is to avoid
having to compute exposed faces after taking a closed convex hull.
The lemma far controls reflected constraints. ki supplies an open box.

Contact: at scale s=2^(-n) use (s+u,-s²-2su-d,z), 0<=u<=s/8.
The slack of another scale t is d+(s-t)^2+2(s-t)u. Distinct dyadic
scales differ by at least a factor two; aux and member verify all
infinitely many constraints at once.

Scale: choose R=2^(-n), n>=N and RN<=1/100. Use s_k=R 2^(-k)
for k<N, so R²<=s_k<=R. Put δ=R^8/100, step=R³δ/20,
D0=R²δ/100, u_j=jδ, z_i=-i step. The three arrays of vectors are
  A_i=(0,0,z_i), B_j=(0,4-4u_j,-2+u_j),
  C_k=(2s+s/8,100-2s²-2s(s/8),-D0), s=s_k.
Scale.hits witnesses every triple at
(s+u_j,-s²-2su_j,z_i). On A_i and C_k the two support halfspaces
force exact equality D=0; their common point has -D0<=z<=z_i and
s<=x<=s+s/8. Membership in B_j forces |x-s-u_j|<δ/2.
This pins down j. The taper is now thinner than step, so i is unique;
disjoint scale windows force k to be unique. This is Scale.unique.
Family: choose t=floor(N/3); the first t indices use A, the next t use
B, all remaining indices use C. Thus no padding or subsequence is needed.

## External topology (not proved in Lean)

Void.AlexanderNerve in Nerve.lean is the finite closed convex nerve
theorem plus Alexander duality in degree two over F₂, stated as a
classification of simplicial cocycles modulo coboundaries. It ranges
over arbitrary finite nonempty-member compact convex families in R³,
not just translates, and does not assume any lower bound. Reference:
Aronov, Cheong, Dobbins and Goaoc, https://arxiv.org/pdf/1502.01779#page=13,
§5, Lemma 7, count ALL complementary components as β₂+1. They use
real coefficients; here we use the field version of the same proof.
For closed convex covers see also Bauer et al., Theorem 3.9,
https://arxiv.org/abs/2203.03571. For Alexander duality see Hatcher,
Algebraic Topology, Corollary 3.45 (or its field version). For a finite
union, a small ball about any member point avoids all bodies missing
the point; within the ball the union is star-shaped. Thus it is compact
and locally contractible. The exterior has exactly one unbounded
component, since outside a sufficiently large ball it contains the
whole connected outside region. Reduced degree zero homology of the
complement in the sphere therefore has a basis indexed by the bounded
components. By duality it is H² of the union, hence H² of its finite
nerve. Choosing a basis gives a classification by h bits, where h is
the number of bounded components. Values off the increasing nerve
simplices are immaterial and can be extended by zero. The code need
not be linear, just constant and separating on classes and surjective
on cocycles. This is a typed hypothesis, not a custom Lean axiom.

## Counting argument (checked)

On increasing triples, closed2 tests the ordinary alternating
coboundary on all tetrahedra, and sameClass tests the difference
against a pair cochain on all triangles. Paint arbitrary bits on the
first t³ rainbow triangles, zero elsewhere. Maximality proves these
are cocycles. To recover the paint vector, store its class code and
the pair cochain giving its difference from a chosen representative
with that code. This is injective by recover, so t³<=h+N².
Surjectivity gives h<=N³ independently. The final arithmetic gives
the stated uniform constants. No computation of Betti numbers is
trusted. The theorem is conditional only on the stated topology.
