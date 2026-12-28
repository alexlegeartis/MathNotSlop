# The centroid and Santaló point can be almost the full chord apart (2011)

## Original question and related work

Meyer, Schütt and Werner, *New affine measures of symmetry for convex bodies*, Advances in Mathematics 228 (2011), 2920–2942, [DOI](https://doi.org/10.1016/j.aim.2011.08.002), [author revision of 22 July 2011](https://case.edu/artsci/math/werner/publications/MSW-revision07-22-11.pdf#page=3), p. 3 after Theorem 1, ask whether the chord-normalized distance between the centroid and Santaló point tends to one for an appropriate sequence of convex bodies. Equivalently, writing φ_{g,s}=1−d_K(g,s), they ask whether φ_{g,s}(K_n)→0. Here d_K(a,b) uses the length of the chord through the two points, not directional width.

The broader question for two arbitrary affine invariant points and the analogous John–Löwner question were answered by [Mordhorst (2017)](https://arxiv.org/abs/1509.06023), preprint Theorem 6.3 and §6.2. [Safronenko (2021)](https://arxiv.org/abs/1908.01058), preprint Lemmas 2.2–2.3 and 3.1, §4 and Lemma 4.4, gives two-base centroid and mixed-volume identities (crediting Meyer–Schütt–Werner and Pajor), product factorization, and complementary boundary constructions for the centroid and John or Löwner center, including the same cube–crosspolytope hull for fixed c=1/e with reversed heights. The contribution here is the varying c→0 and the uniform polar-centroid estimate for the Santaló case, not the hull or product mechanism itself.

## Theorem

There are full-dimensional convex polytopes P_N⊂R^N for every sufficiently large integer N such that
    φ_{g,s}(P_N)=1−d_{P_N}(g(P_N),s(P_N))=O(N^{-1/4}).
In particular the original limit is zero, so a uniform upper bound c<1 is false. No sharp rate or sharp finite-dimensional value is asserted. 

## Proof

Use d as a base dimension, not the distance function. Put δ=d^{-1/4} and c=δ/(16 log d), for d sufficiently large. Write B_∞^d=[-1,1]^d, B_1^d={x:Σ|x_i|≤1}, and e for the last coordinate unit vector in R^{d+1}. Construct the polytope

    K=conv[(B_∞^d,0),(cd B_1^d,1)].

It is full-dimensional. It is invariant under every independent sign change in the first d coordinates; uniqueness and affine covariance of the centroid and Santaló point force them onto the last axis. Write g(K)=g e and s(K)=s e, where 0<g,s<1.

### 1. Centroid near the bottom, at height asymptotic to c

At axial height u∈[0,1] the horizontal section is (1−u)B_∞^d + cd u B_1^d. For nonnegative a,b the volume of a B_∞^d+b B_1^d equals
    2^d Σ_{j=0}^d binom(d,j) a^{d-j} b^j/j!.
Indeed it consists of vectors satisfying Σ_i(|x_i|−a)_+≤b. In each orthant classify the j coordinates outside the cube; the inside coordinates have product volume a^{d-j}, the nonnegative excess variables form a j-simplex of volume b^j/j!, and all boundaries have measure zero. The expression extends continuously to endpoints.

Integrating the section volumes over u and multiplying by u for the axial first moment, use
    ∫_0^1 u^j(1−u)^{d-j}du=j!(d−j)!/(d+1)!,
and the mean of this beta density is (j+1)/(d+2). The j-th integrated term's mass is 2^d (cd)^j/[j!(d+1)]. Thus, for J distributed as Poisson(cd) conditioned on J≤d,
    g=(E J+1)/(d+2).
Writing Z∼Poisson(cd), E J=cd [1−P(Z=d | Z≤d)] by j (cd)^j/j!=cd (cd)^{j−1}/(j−1)!. Since P(Z≥d)≤c by Markov, the conditional mass at d is at most c/(1−c). Also cd→∞. Consequently g/c→1 and, for all large d,
    c/2 ≤ g ≤ 2c.

### 2. A uniform polar centroid estimate

For t∈(0,1) set L_t=(K−t e)^°. Directly from the two support functions, a point (x,y)∈R^d×R is in L_t exactly when
    ||x||_1 ≤ 1+t y,
    cd ||x||_∞ ≤ 1−(1−t)y.
Thus the axial range is [−1/t,1/(1−t)] and at each y the section is a crosspolytope of radius r(y)=1+t y truncated by a cube of half-side U(y)=[1−(1−t)y]/(cd). Let h(t) be the axial coordinate of the centroid of L_t. Its other coordinates vanish by symmetry.

We prove the uniform bound
    h(t) ≥ 1−3δ,    δ c ≤ t ≤ 2c,
for all sufficiently large d.

For y in the fixed-at-d interval I=[1−δ,1−δ/2], the range is valid, r(y)≤2, and
    U(y)/r(y) ≥ δ/(4cd),
because 1−(1−t)y≥1−y≥δ/2. If X is uniform on the unit crosspolytope, its absolute coordinates have the distribution (E_1/S,...,E_d/S), where E_i are independent exponential random variables of mean one and S=Σ_{i=1}^{d+1} E_i. This follows by the change of variables to the total and the d independent simplex coordinates: the Jacobian S^d and product density e^{-S} give the uniform simplex law independently of S. Independent signs restore the crosspolytope orthants. On the event
    max_{i≤d} E_i≤δ/(8c)=2 log d,   S≥d/2,
one has max_i |X_i|≤δ/(4cd). Its probability tends to one, uniformly (it depends only on d): the union bound gives P(max E_i>2 log d)≤1/d, and applying Markov to e^{-S} yields P(S<d/2)≤e^{d/2}2^{-(d+1)}. Hence this event has probability≥1/2 for all large d. Thus every y in I has section volume at least
    (1/2)|B_1^d| [1+t(1−δ)]^d.

On the opposite range y≤1−2δ, section volume is at most
    |B_1^d| [1+t(1−2δ)]^d,
since it is contained in the crosspolytope of radius r(y), nonnegative throughout the axial range. The length of that range is at most 1/t+2 for t≤2c<1/2. The interval I has length δ/2. Integrating bounds, the fraction p_t of |L_t| below height 1−2δ satisfies
    p_t ≤ [4(1/t+2)/δ] [(1+t(1−2δ))/(1+t(1−δ))]^d
        ≤ [4(1/t+2)/δ] exp(−tδ d/2).
The last inequality follows from 1−tδ/[1+t(1−δ)]≤exp(−tδ/2). Uniformly for t∈[δc,2c], the prefactor is O(d^{3/4} log d), while
    t δ d ≥ δ² c d = d^{1/4}/(16 log d).
Hence p_t tends to zero faster than any power of d^{-1}. The lowest possible height is −1/t, and 1/t is itself at most 16 d^{1/2} log d. Therefore
    h(t) ≥ (1−2δ)(1−p_t)−p_t/t ≥ 1−3δ
for all large d, as asserted. This keeps the lower-tail moment, not merely the probability, under uniform control.

### 3. Santaló point even closer to the bottom; polar centered at centroid has upper-close centroid

Let F(t)=|L_t|. For sufficiently small a, the map v=(x,y) ↦ v/(1−a y) sends L_t bijectively to L_{t+a}, with Jacobian (1−a y)^{−(d+2)}. To check this, inequalities (K−(t+a)e)·v/(1−a y)≤1 are equivalent to (K−t e)·v≤1. Positivity of denominator holds uniformly by compactness, and the inverse is the opposite shift. The rank-one determinant formula gives the stated Jacobian. Differentiating on a small compactly contained interval gives
    F'(t)=(d+2)∫_{L_t} y dV=(d+2)|L_t| h(t),
    F''(t)=(d+2)(d+3)∫_{L_t} y² dV>0.
Thus F is strictly convex, its minimum along the axis is attained at s, and F'(δ c)>0 by step 2. It follows that
    0<s<δ c.
At t=g, the bounds c/2≤g≤2c put g in the range of step 2 for large d. Let L=L_g=(K−g e)^°, and write h=h(g). Then g(L)=h e,
    h≥1−3δ,    B:=1/(1−g) the upper endpoint of L on its own axis.
Also s(L)=0 by the standard polar-centroid characterization (MSW p5 Lemma2): the centroid of L°=K−g e is zero. In particular 0<h<B, with h interior as a centroid.

### 4. Combine the two different nearly-boundary effects

Set P=K×L in R^{2(d+1)}. Its centroid is (g e,h e), and its Santaló point is (s e,0) by product factorization (also Safronenko Lemma3.1). For completeness, if U,V have dimensions m,n and u,v are interior points, then
    ((U−u)×(V−v))° = {(a,b): h_{U−u}(a)+h_{V−v}(b)≤1},
so its polar volume equals
    |(U−u)°| |(V−v)°| m!n!/(m+n)! .
Indeed for fixed a in (U−u)°, the b-section has volume (1−h_{U−u}(a))^n |(V−v)°|. Gauge sublevel volume scales as t^m, giving integral m∫_0^1 t^{m−1}(1−t)^n dt=m!n!/(m+n)!. This positive constant is independent of u,v, and the minimizing interiors factor. The centroid factors directly by Fubini.

Parameterize the whole line through g(P) and s(P) by
    w(λ)=((g+λ(s−g))e,(1−λ)h e), λ∈R.
The centers correspond to λ=0,1. The first axial coordinate must be nonnegative for w∈P, hence λ≤g/(g−s)=1+s/(g−s). The second must be ≤B, hence λ≥1−B/h=−(B−h)/h. Since both centers are in the interior, the chord contains the unit parameter interval, and its parameter length is at most
    1+ s/(g−s)+(B−h)/h.
The exact MSW chord ratio is the reciprocal of this parameter length, since the norm of the line direction cancels. By step 3 and c/2≤g≤2c,
    s/(g−s) ≤ δ/(1/2−δ)=O(δ).
Also B≤1+4c for large d, h≥1−3δ, and h≤B. Since c≤δ,
    (B−h)/h=O(δ).
It follows that
    0 ≤ φ_{g,s}(P) ≤ [s/(g−s)+(B−h)/h]/[1+s/(g−s)+(B−h)/h] = O(d^{-1/4}).
The line itself, not the projection of all P along it, is essential. For N even large choose d=N/2−1, and for N odd large use the even construction of dimension N−1 times the interval [−1,1]. Both centers of the interval are 0, so product factorization and constant last coordinate on the chord leave the ratio unchanged. This gives the required full sequence in every dimension, with arbitrary polytopes for the finitely many small dimensions. ∎


## AI Usage

OpenAI Dot developed the construction, derived the estimates, checked the historical formulation, and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematics researcher independently checked the full mathematical proof, the precise primary-source question, and the scoped priority search, and identified the additional attribution to Safronenko's earlier fixed-parameter hull and centroid formula. No human peer review or formal proof verification is claimed.
