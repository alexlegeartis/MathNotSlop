# Cantor extensions with a totally minimal complement (2016)

Note 2409. Alexey Kravatskiy. First published 29 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We prove that every nonempty compact metrizable zero-dimensional system admits a Cantor extension whose exterior full orbits are dense under every positive power. Exterior full orbits are possible exactly for surjective base maps. A homeomorphic base admits a homeomorphic extension. Every finite nonempty union of positive divisor sets thus occurs as an exact hyperspace period set of a Cantor homeomorphism, answering the linked questions of Fernández, Good and Puljiz (2016).

Fernández, Good and Puljiz ask in [Question 9.1 of their 2016 preprint, p. 17](https://arxiv.org/pdf/1602.03127v1#page=17) and [Question 10.1 of the accepted manuscript, p. 19](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/31936355/periodicity_20_Sep_rev.pdf#page=20) (published in 2018) [2] whether a prescribed system admits a Cantor extension with a totally minimal complement. By this we mean density of every bilateral orbit of every positive power through an exterior point, not minimality on the whole extension. Puljiz's thesis, [Question 4.32, p. 85](https://matep.github.io/theses/Puljiz17PhD.pdf#page=94), [3] explicitly asks for the broader class of zero-dimensional systems. The authors also conjecture realization of finite unions of divisor sets as exact periods in the hyperspace and suggest a cyclic gluing construction. Our construction uses residue-complete marker words and a quotient preserving the base system.

A Cantor space is nonempty, compact, metrizable, with a clopen basis and no isolated points. A full orbit is a bilateral sequence satisfying $F(u(j))=u(j+1)$; exterior means outside the embedded base.

**Theorem 1.**
Let $K$ be a nonempty compact metrizable space with a clopen basis, and $f:K\to K$ continuous. There are a Cantor space $Z$, a continuous $F:Z\to Z$ and an embedding $i:K\to Z$ such that $Fi=if$, $i(K)$ is closed nowhere dense, and both $i(K)$ and its nonempty complement are forward invariant. For every full orbit $u:\mathbb Z\to Z$ with $u(0)$ exterior, the set $\{u(mk):k\in\mathbb Z\}$ is dense in $Z$ for every integer $m\ge1$.

Such an extension with an exterior full orbit exists if and only if $f$ is onto. When $f$ is onto, $F$ can be chosen onto, with both pieces mapped onto themselves and the exterior restriction a homeomorphism. Every exterior point then has a unique full orbit. If $f$ is a homeomorphism, $F$ is a homeomorphism.

Consequently, for every finite nonempty set $P$ of positive integers there is a Cantor homeomorphism whose induced map on the nonempty compact hyperspace has exact positive period set

\[
D(P)=\{d\in\mathbb N:d>0,\ \exists r\in P,\ d\mid r\}.
\]

The empty period set is impossible.


**Proof.**

### The case of a nonsurjective map

Write $B=i(K)$. Suppose an exterior full orbit exists and the stipulated density property holds. Its negative half-orbit consists of exterior points (by forward invariance of $B$), and its positive half remains exterior as well. The compact, hence closed, set $F(Z)$ contains the entire full orbit, so density implies $F(Z)=Z$. Forward invariance of both pieces now gives $F(B)=B$; by injectivity of $i$, the map $f$ is onto.

For any continuous $f$, take $Z=K\times\{0,1\}^{\mathbb N}$, $i(x)=(x,0^\infty)$ and $F(x,v)=(f(x),0v)$, with $0v$ obtained by prepending zero. This is a Cantor space: compactness and metrizability are preserved by the countable product, the product has a clopen basis, and every basic neighborhood permits variation of a sufficiently late binary coordinate. The embedded subset is closed nowhere dense, its complement nonempty, and both are forward invariant. On any full orbit every binary coordinate at time zero is zero, since there is a predecessor of arbitrary depth. Even a full orbit for $F^m$, $m\ge1$, has this property, by prepending $m$ zeros at each step. Thus no full orbit is exterior. This supplies literal existence for nonsurjective $f$, not a nonvacuous extension. In particular, the nowhere-density observation of the source is immediate from the density condition if an exterior full orbit exists; our construction ensures nowhere density also in the vacuous case. In what follows assume $f$ onto.

### Marker words with all residues

Use the compact alphabet $A=K\sqcup\{*\}$, with isolated marker $*$. For a finite word $W$ and integer $h$, say $W$ occurs at $h$ in $x\in A^{\mathbb Z}$ if $x_{h+j}=W_j$ for each $0\le j<|W|$, with zero-based word indices. Let $R(a,l)$ be the length-$l$ word $a,f(a),\ldots,f^{l-1}(a)$, regarded as letters in $K$. The empty word is allowed. Choose a dense sequence $(d_j)_{j\ge0}$ in $K$.

Start $W_0=*$. Construct $W_{n+1}$ solely from copies of $W_n$ separated by gaps $R(a,l)$, including empty gaps. Begin with three copies of $W_n$ separated by gaps $R(d_0,n+1)$. Designate the middle copy; this gives at least $n+1$ letters of margin on either side. Next append between copies each gap $R(d_j,2n+1)$ for $0\le j\le n$. Then append further copies so that designated starts of $W_n$ realize every residue modulo $M=(n+1)!$. In increasing order of residues $r$, if the current word has length $L$, append an orbit gap $R(d_0,l)$ with $l$ the least nonnegative residue of $r-L$ modulo $M$, and then $W_n$. Its start is congruent to $r$. Additions to the right do not disturb the margins or earlier starts. All words begin and end in the marker. Each marker in $W_{n+1}$ lies in a copy of $W_n$: orbit gaps contain no markers, and all letters of $W_{n+1}$ arise from these concatenations.

Place $W_0$ at site zero. Place successive $W_{n+1}$ so that its designated copy of $W_n$ is in the previously assigned position. The left endpoints decrease and the right endpoints increase by at least $n+1$; the nested intervals exhaust $\mathbb Z$. Their compatible letters define $z\in A^{\mathbb Z}$, with marker at zero. Let $Y$ be the closure of the integer shifts of $z$, and $g$ the shift homeomorphism of $Y$, with convention $(gx)_j=x_{j+1}$. It is well-defined because the shift and its inverse preserve the orbit and its closure. The space $Y$ is compact metrizable and zero-dimensional as a closed subspace of the countable product.

Every marker of $z$ lies in some occurrence of $W_n$ for each $n$: place the marker in a sufficiently large $W_N$ and descend through the copies containing it. The assertion persists in the orbit closure, since for fixed $j,n$ the condition

\[
x_j\ne *\quad\text{or}\quad
\exists k\in\{0,\ldots,|W_n|-1\}: W_n\text{ occurs at }j-k
\]

is a finite union of closed sets. Here the marker is clopen, and exact word occurrence amounts to finitely many closed coordinate conditions. Thus every marker-containing point of $Y$ contains every $W_n$.

### Total minimality and the marker-free subsystem

Let $B$ consist of marker-free points of $Y$. It is closed and shift invariant in both directions, and its complement is dense, containing the orbit of $z$. For any marker-containing $y\in Y$, any nonempty relatively open $U\subset Y$ and $m\ge1$, choose a shift of $z$ in $U$, say $g^az$. A basic neighborhood of this point inside $U$ imposes conditions on finitely many coordinates $I$. Choose $n\ge m$ with the finite set $I+a$ and the index $a$ lying in the placed $W_n$ interval. If $t$ is the offset of $a$ there, obtain an occurrence of $W_{n+1}$ in $y$ at $h$. Among its designated $W_n$ starts $p$, choose one for which $h+p+t\equiv0\pmod m$, possible because all residues modulo $(n+1)!$ occur. With $h+p+t=mk$, the word identity gives

\[
(g^{mk}y)_j=(g^az)_j\qquad(j\in I).
\]

So $g^{mk}y\in U$. This proves dense bilateral $m$-step orbits for every exterior $y$.

The word $z$ is nonperiodic: if a nonzero integer $h$ were a period, all integer multiples of $h$ would be markers, whereas arbitrarily long marker-free sample intervals contain such multiples. Hence the shifts of $z$ are pairwise distinct. Both the even shifts of $z$ and the odd shifts of $z$ are dense by the preceding calculation at $m=2$ (applied also to $gz$). Every nonempty open subset therefore contains two different points, proving $Y$ perfect.

Adjacent $K$ letters in $z$ obey $x_{j+1}=f(x_j)$: each finite adjacent pair lies in a placed $W_n$, and different orbit gaps are separated by markers. This assertion is closed, since $f$ is continuous and $K$ Hausdorff, so holds throughout $Y$. Thus a marker-free $y$ is a full $f$-history. Conversely, for a full $f$-history $b$, consider any cylinder neighborhood of its embedded letter sequence, and enclose its specified indices in $[-N,N]$. The finite sequence of maps $f^j$, $0\le j\le 2N$, is continuous, so choose $d_a$ close enough to $b(-N)$ that the iterates meet all its cylinder requirements. At a stage $n\ge\max(N,a)$, the sample $R(d_a,2n+1)$ occurs in $z$. Its appropriately shifted occurrence meets the cylinder. Hence the entire embedded history belongs to $Y$ and $B$. Projection $p:B\to K$, $p(y)=y_0$, is continuous and satisfies $p(gy)=f(p(y))$. It is onto because any $x\in K$ extends to a full $f$-history: use $f$ forward, and recursively choose predecessors from surjectivity.

### Collapse exactly the history fibres

Take the quotient $q:Y\to Z$ by the equivalence relation identifying two points of $B$ precisely when their images under $p$ agree and leaving every other point a singleton. An explicit tag in $K\sqcup Y$ encodes this relation: $y\in B$ is tagged by $p(y)$ in $K$; otherwise it is tagged by $y$ in $Y$. Put $i(x)=q(b)$ for any $b$ with $p(b)=x$. This is well-defined and injective. The shift induces $F(qy)=q(gy)$, since $B$ is invariant both ways and $p$ intertwines the dynamics. The quotient property gives continuity.

We give the separation argument, rather than assuming an arbitrary quotient retains zero-dimensionality. In the compact zero-dimensional Hausdorff space $Y$, disjoint compact sets can be separated by a clopen set, by a finite subcover of separating clopen neighborhoods. Two exterior classes, or an exterior and an interior class, are separated by a clopen neighborhood of one exterior point disjoint from $B$ and the other point when necessary. It is saturated. For different interior classes choose a separating clopen subset of $K$; the inverse images in $B$ of it and its complement are disjoint compact sets in $Y$. Separate them by a clopen in $Y$; its intersection with $B$ is exactly the required union of fibres, so it too is saturated. The quotient therefore has clopen separators. It is compact, totally separated and hence Hausdorff, with a clopen basis by compactness. Its clopens inject by pullback into the countable clopens of $Y$ (every clopen is a finite union of members of a countable basis). Thus it is second countable and metrizable. The map $p$, being a continuous surjection from compact to Hausdorff, is quotient, hence $i$ is continuous and thus an embedding.

For $y$ outside $B$, every open subset of $Y$ disjoint from $B$ is saturated; hence $q$ restricts there to a homeomorphism onto the exterior. It follows that $F$ has the designated complementary homeomorphism (conjugate to the shift). The map $F$ is onto by surjectivity of the shift, and intertwining plus onto $f$ yields $F(i(K))=i(K)$. Exterior is nonempty and mapped onto itself. The embedded set $i(K)$ is closed and nowhere dense, since $B$ is closed with empty interior and $q$ is quotient. No point of $i(K)$ is isolated because the exterior is dense. An isolated exterior point would give an isolated point in $Y$ by its singleton preimage, impossible. Thus $Z$ is Cantor.

Any exterior bilateral $F$-orbit stays exterior at all times and lifts uniquely under the complementary homeomorphism to a bilateral shift orbit; equivalently each such orbit is determined by its exterior point at time zero. Every positive-power subsequence of the lifted orbit is dense in $Y$ by the preceding argument, and its continuous surjective image is dense in $Z$. Because the exterior restriction is a homeomorphism, every exterior full orbit of $F^m$ arises this way. If $f$ is injective, $F$ is also injective: the two invariant pieces are disjoint and $F$ is injective separately on each. A continuous bijection of a compact Hausdorff space is a homeomorphism. This proves the full extension assertion, including the precise nonvacuity criterion.

### Hyperspace periods

For a continuous map $H$, write $\mathcal P(H)$ for the set of positive minimal periods of nonempty compact sets $L$ under $L\mapsto H(L)$. The induced image map for a homeomorphism is itself a homeomorphism of the nonempty compact hyperspace: image under the inverse is its inverse, and both image maps are continuous in the Vietoris topology (equivalently the Hausdorff topology on compact subsets of a compact metric space). For the period calculation one may forget the topology on the hyperspace, since coercion from a nonempty compact set to its carrier is injective and intertwines the image maps, preserving minimal periods exactly.

We first describe an elementary finite cycle. Suppose there are compact sets $T_j$ indexed by $\mathbb Z/r\mathbb Z$ with $H(T_j)=T_{j+1}$, and each $T_j$ contains a point lying in no other $T_i$. Then for $d\mid r$, $d>0$, the union of copies with indices reducing to zero modulo $d$ has period $d$. Indeed $d$ is a return time by rotation. Any return time $n$ must satisfy $n\equiv0\pmod d$, as is witnessed by the private point in $T_n$, since $T_0$ was included. This finite nonempty compact union attains $d$.

On $C\times\mathbb Z/r\mathbb Z$ with $C$ a Cantor space, rotate the second coordinate and keep the first fixed. The map has $r$th power the identity, so every compact-set period divides $r$. The preceding cycle argument gives every positive divisor, with $T_j=C\times\{j\}$.

If $\mathcal P(f)$ has already been realized by a homeomorphism of a Cantor space $K$, use the preceding construction to extend it to a Cantor homeomorphism $g$ of $Y$ with $i(K)=B'$ closed nowhere dense, and exterior total minimality relative to $Y$. Form $Y\times\mathbb Z/r\mathbb Z$, identify the $r$ copies of $i(x)$ for each $x\in K$, and leave all other points distinct. This is the same quotient construction as above applied to the closed nowhere dense set $B'\times\mathbb Z/r\mathbb Z$ and the projection to $K$. The topology, separation and perfectness arguments did not need dense powers; they apply here unchanged. The map $(y,j)\mapsto(g(y),j+1)$ descends to a homeomorphism $H$ of the quotient, since $f$ and $g$ are homeomorphisms. Denote by $q_j:Y\to Z$ the map of the $j$th sheet, and $T_j=q_j(Y)$. Each $T_j$ is compact, they cover $Z$, $H(T_j)=T_{j+1}$, and all copies of $B'$ are glued identically. Exterior points have unique sheet, so each $T_j$ has a private point. The cycle argument gives all divisors of $r$. The embedded $K$ has exactly its old compact-set periods (compact preimages under its embedding, and conjugacy of the induced image maps).

Conversely, let $L$ be nonempty compact of positive period $k$ under $H$. If $L$ is wholly in the embedded $K$, its period is an old period. Otherwise $L$ contains $q_j(y)$ for an exterior $y$. Since $H^{kr}$ fixes $L$ and $H$ is injective, all points of its full $kr$-step orbit remain in $L$, in both directions. The positive integer $kr$ is a multiple of $r$; this orbit is $q_j$ of the corresponding $g^{kr}$-orbit. The latter is dense in $Y$, hence closedness of $L$ implies $T_j\subseteq L$. The same holds for any other exterior point in $L$. All its interior points already lie in $T_j$, since the base $K$ is contained in every sheet. Thus every point of $L$ belongs to a whole sheet contained in $L$. Since $H^r$ maps each sheet onto itself, $H^r(L)=L$, and its minimal period divides $r$. Therefore

\[
\mathcal P(H)=\mathcal P(f)\cup\{d>0:d\mid r\}.
\]

Starting with the finite cycle and iterating this operation along a finite nonempty list of positive generators realizes exactly $D(P)$ for the corresponding finite set, with repetitions immaterial.

Finally, for an arbitrary continuous map $H$ on a nonempty compact Hausdorff space $Z$, the decreasing nonempty compact sets $H^n(Z)$ have nonempty compact intersection $C$. We have $H(C)=C$: inclusion is immediate, and for $x\in C$ the nested compact nonempty sets $H^n(Z)\cap H^{-1}(\{x\})$ have a common point. Thus 1 is always a hyperspace period.
$\square$


## Related work

The original paper [2] already constructs an almost-totally-minimal Cantor homeomorphism (Theorem 6.1 of v1) and two-generator period sets (§7), and proposes the cyclic gluing used here. Their proof of Theorem 6.1 uses factorial moduli and coprime cover lengths to obtain density for every positive power. Puljiz’s thesis [3, Theorem 4.21 and Corollary 4.24, pp. 72–74] gives extensions for minimal zero-dimensional systems and their powers; Theorem 4.26 gives two-generator examples.  The earlier marker construction in Salo’s Lemma 3 [4, p. 19] for finite-alphabet quasiminimal subshifts yields ordinary dense orbits of points containing a new marker, not the arbitrary compact-alphabet relative extension with all positive powers. Salo’s sparse-trace subshifts [5] and Artigue’s almost minimal subshift with a common expansivity constant for positive powers [1] are related, but do not give this extension. In particular Salo’s 22 December 2026 preprint [6, pp. 5–6] already reports Lean formalizations of total minimality and unique sampling on arithmetic progressions for an infinite binary subshift. Its nested residue mechanism is related to ours. The reported Lean theorems were inspected, but the linked repository was inaccessible, and no independent replay was performed. The earlier work does not state the prescribed-system extension or subsequent hyperspace gluing. No priority or first-formalization claim is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5402f6187fd49584f11f0b6cfc666ab143932c9c/results/topology/fernandez-good-puljiz-relative-total-minimality-extension/lean) verifies the complete extension theorem for an arbitrary nonempty compact metrizable space with a clopen basis, including the nonsurjective case, the precise existence criterion for an exterior full orbit, the stronger surjective and homeomorphic variants, and the unique exterior full orbit. The finite residue construction, history projection, quotient separation, Cantor topology, cyclic gluing and the exact finite period set are proved internally. The hyperspace statements use the actual type of nonempty compact subsets and its induced homeomorphism; a nonempty invariant compact core gives period one for every continuous self-map of a nonempty compact Hausdorff space. There are no external theorem parameters (grade A). All 29 accepted modules independently replayed successfully, and all 230 audited statements use only standard Lean axioms or none.

## AI Usage

OpenAI Dot developed the marker-word construction, quotient and hyperspace gluing argument, and the Lean formalization, building on the authors’ gluing proposal and the earlier methods credited above.

## AI Reviewers

A separate OpenAI Dot review reconstructed the mathematical proof, checked the original questions and related prior work, verified the exact formal scope and independently replayed all accepted Lean sources. This is AI review.

## Revision history

The revision retains the marker and residue method, history-fibre quotient and cyclic gluing. It replaces metric nets by samples from a dense sequence, uses factorial residue moduli and finite closed occurrence conditions, and gives the explicit quotient and actual hyperspace proofs to match Lean. It distinguishes the vacuous nonsurjective case from the nonvacuous extension. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/topology/fernandez-good-puljiz-relative-total-minimality-extension/note.pdf) remains available.

## References

[1] Alfonso Artigue. Expansivity constants of powers of almost minimal subshifts. 2026.
[arXiv:2612.29829v1](https://arxiv.org/abs/2612.29829v1)

[2] Leobardo Fernández, Chris Good, and Mate Puljiz. Almost minimal systems and periodicity in hyperspaces. *Ergodic Theory and Dynamical Systems*, 38(6):2158–2179, 2018.
[doi:10.1017/etds.2016.123](https://doi.org/10.1017/etds.2016.123)  [arXiv:1602.03127v1](https://arxiv.org/abs/1602.03127v1)

[3] Mate Puljiz. [On coarse graining and other fine problems](https://matep.github.io/theses/Puljiz17PhD.pdf). PhD thesis, University of Birmingham, 2016. Title page September 2016; archived 2017.

[4] Ville Salo. Decidability and universality of quasiminimal subshifts. *Journal of Computer and System Sciences*, 89:288–314, 2017.
[doi:10.1016/j.jcss.2017.05.017](https://doi.org/10.1016/j.jcss.2017.05.017)  [arXiv:1411.6644v1](https://arxiv.org/abs/1411.6644v1)

[5] Ville Salo. Subshifts with sparse traces. *Studia Mathematica*, 255(2):159–207, 2020.
[doi:10.4064/sm190212-18-10](https://doi.org/10.4064/sm190212-18-10)  [arXiv:1605.09623v4](https://arxiv.org/abs/1605.09623v4)

[6] Ville Salo. A totally minimal and totally expansive subshift. 2026.
[arXiv:2612.36957v1](https://arxiv.org/abs/2612.36957v1)
