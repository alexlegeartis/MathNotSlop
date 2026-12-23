# Original question

Let $E$ be the middle-thirds Cantor set. For an integer $B\ge2$, $T_{[B]}(E)$ consists of the closed $B$-adic cells meeting $E$, with unit edges between each cell and its parent. Let $\nu_B$ be the pushforward to $E$ of the root harmonic measure of simple random walk on this tree. The triadic law $\nu_3$ is Cantor–Lebesgue measure, denoted by $\nu$. Benjamini and Peres (Benjamini and Peres 1992) retain only cells whose interiors meet $E$ and denote the same laws by $\mu_{\mathcal C,B}$. The endpoint-only branches in the closed-cell version have no effect, as shown below.

> “Is $\mu_{\mathcal C,2}$ singular relative to Cantor measure $\mu_{\mathcal C,3}$?” *Benjamini and Peres, Question 1, [p. 591](https://www.numdam.org/article/AIHPB_1992__28_4_557_0.pdf#page=36) (Benjamini and Peres 1992)*

Lyons and Peres restate it as Question 16.7 in the 2013 draft (Lyons and Peres 2013) and the 2016 book (Lyons and Peres 2016, 542).

# Result and proof



**Theorem 1**. *If $B$ is a power of $3$, then $\nu_B=\nu$. For every other integer $B\ge2$, we have $\nu_B\perp\nu$.*



#### Electrical estimates.

Put $s=\log 2/\log 3$. On a copy of $E$ of extent $\ell$, its normalized Cantor measure assigns to an interval $I$ at most $4(|I|/\ell)^s$. Indeed, for relative length in $(3^{-(k+1)},3^{-k}]$, the interval meets at most two level-$k$ ternary cylinders, each of mass $2^{-k}$.

An atomless probability on the Cantor points of a cell lifts to a unit flow down from that cell, assigning each descendant edge the probability of its cell. At any level the sum of squared edge currents is at most the largest edge current. Applying the interval bound to $\nu$ gives a finite-energy unit flow at the root, so the walk is transient. Its harmonic measure is the minimum-energy unit flow (Lyons and Peres 2016, chap. 2). This flow has no atoms: an atom would carry the same positive lower bound on the current along infinitely many edges. Thus endpoint duplications in the closed-cell coding do not affect cell masses. A cell meeting $E$ only at endpoints leads only to finitely many individual rays, and has zero conductance to infinity. Every cell of positive $\nu$-mass contains a full small ternary cylinder in its interior, so it has positive descendant conductance. Current division then shows that every such cell also has positive $\nu_B$-mass.

If a child branch of a cell $J$ contains a copy of $E$ of extent $\ell$, put its normalized Cantor flow through that branch. Thomson’s principle gives the branch conductance $g$, including the edge from $J$, the lower bound $$g^{-1}\ \le\ \sum_{j\ge1}\min\{1,\,4(B^{-j}|J|/\ell)^s\}.$$ Each child’s branch conductance is at most $1$, by its initial unit edge. Thus the conditional harmonic mass of the specified child, the ratio of $g$ to the sum of branch conductances, is at least $g/B$.

If $B=3^k$, the cells whose interiors meet $E$ form the regular $2^k$-ary tree of ternary cylinders at levels $kn$. The extra closed-cell rays carry no current. By symmetry, each surviving cell at level $n$ has mass $2^{-kn}$, which gives $\nu_B=\nu$.

#### A split with different conditional masses.

Fix $B$ not a power of three and choose a small $\epsilon>0$, with $\epsilon<1/(100B)$. Let $l=3^{-m}$ be the extent of a ternary cylinder and $y$ the left endpoint of its right third, so that $(y-l/3,y)$ is a gap and $y+(l/3)E$ is a copy of $E$. In a $B$-adic cell $J$ of length $h=B^{-n}$, let $u$ be the first subdivision point from the left. Suppose $$\label{witness}
   3(1-1/B+2\epsilon)<a:=l/h<3,\qquad
   \epsilon h<u-y<2\epsilon h .$$ Then $J=[u-h/B,u+(1-1/B)h]$ lies strictly inside $(y-l/3,y+l/3)$. Its first child sees only the portion of the right Cantor copy between $y$ and $u$. Beyond $u$, the interval $y+(l/3)[2/9,1/3]$ is wholly inside $J$. It is a ternary cylinder of level $m+3$, so $\nu(J)\ge2^{-m-3}$. Our interval bound shows that the first child’s conditional $\nu$-mass $p$ is at most $16(4\epsilon)^s$.

Inside the first child, take the leftmost nested copy whose extent $\ell$ first becomes at most $\epsilon h/2$. Then $\epsilon h/6<\ell\le\epsilon h/2$. The electrical estimate shows that this child’s conditional $\nu_B$-mass $q$ is at least $1/(B M_\epsilon)$, where $$M_\epsilon=\lceil\log_B(6/\epsilon)\rceil+\frac{4}{B^s-1}.$$ Choose $\epsilon$ small enough that $16(4\epsilon)^s<1/(2B M_\epsilon)$. This is possible since $\epsilon^s\log(1/\epsilon)\to0$. At every cell satisfying <a href="#witness" data-reference-type="eqref" data-reference="witness">[witness]</a> we now have $q-p\ge\delta:=1/(2B M_\epsilon)>0$.

#### A uniform phase choice.

Choose an odd integer $b$ coprime to $3$ with $1/b<\epsilon/8$, large enough that $a_0=3-1/b$ belongs to the scale interval in <a href="#witness" data-reference-type="eqref" data-reference="witness">[witness]</a>. Let $r$ be the multiplicative order of $3$ modulo $b$, and set $L=1+(b-2)r$. Within any level-$(m-L)$ ternary cylinder of left endpoint $t$, a level-$m$ descendant has right-third endpoint $y=t+l(W+2/3)$, where $W$ has $L$ ternary digits in $\{0,2\}$. In particular we may use the $b$ choices $$W_i=2\sum_{j=0}^{i-1}3^{jr},\qquad 0\le i<b.$$ Because $a_0W_i\equiv-2i/b\pmod{1}$, these shifts form a mesh of spacing $1/b$ modulo one. Choose a fixed neighborhood $U$ of $a_0$ in the scale interval, so small that $|a-a_0|(3^L+1)<\epsilon/8$ for $a\in U$. For any phase $t/h$, one of the mesh points $t/h+a_0(W_i+2/3)$ modulo one is within $1/(2b)$ of $1/B-3\epsilon/2$. Replacing $a_0$ by $a\in U$ moves it by less than $\epsilon/8$. The resulting $y/h$ has fractional part between $1/B-2\epsilon$ and $1/B-\epsilon$. Thus the first subdivision mark of that cell satisfies <a href="#witness" data-reference-type="eqref" data-reference="witness">[witness]</a> for every ancestor phase.

Since $\log_B3$ is irrational, density of irrational rotations gives pairs $(n,m)$ with $B^n/3^m\in U$ for arbitrarily large $m$. Choose a sequence of such pairs with increasing $n$ and disjoint ternary blocks from $m-L+1$ through $m+3$. At each pair, given the first $m-L$ ternary digits, choose the witness descendant above, taking the least index if necessary. A $\nu$-random point lands in the specified level-$(m+3)$ cylinder inside its witness cell with conditional probability $2^{-(L+3)}$. Earlier events are measurable before the current block. Iterated conditioning bounds the probability of missing all of $k$ successive trials by $(1-2^{-(L+3)})^k$. Hence almost every point under $\nu$ visits infinitely many such cells in its $B$-adic filtration.

#### From split discrepancies to singularity.

For a $\nu$-positive cell at depth $n$, write $p_i,q_i$ for its child probabilities under $\nu,\nu_B$ and let $A_n=\sum_i\sqrt{p_iq_i}$ be its affinity. This is positive because every $\nu$-positive child has positive $\nu_B$-mass. Always $A_n\le1$; at a witness, the first child alone gives $$1-A_n=\tfrac12\sum_i(\sqrt{p_i}-\sqrt{q_i})^2\ge\delta^2/8.$$ With $J_n$ the depth-$n$ cell at the sampled point, set $D_n=\nu_B(J_n)/\nu(J_n)$. Under $\nu$, the conditional expectation of $\sqrt{D_{n+1}}$ given the cells up to $n$ is $\sqrt{D_n}A_n$. Thus $\sqrt{D_n}/\prod_{j<n}A_j$ is a nonnegative martingale, which has a finite limit almost surely. The product tends to zero by the recurring witness cells. Therefore $D_n\to0$ $\nu$-almost surely. Defining $D_n=+\infty$ on $\nu$-zero cells, we have $\nu_B\{D_n<\eta\}\le\eta$ for every $\eta>0$ by summing the cell masses. It follows that $\nu_B\{D_n\to0\}=0$. This proves mutual singularity.

# Related Work

Benjamini and Peres (Benjamini and Peres 1992) proved base invariance of transience and obtained logarithmic-energy bounds. Their Example 6 gives singular harmonic laws in bases $10$ and $100$ for a different Cantor set specified by decimal digits; it does not answer Question 1. Mozolyako (Mozolyako 2025) explicitly listed the dyadic–triadic question again in 2025. Arcozzi (Arcozzi 2026, sec. 3.3.1) treats a different singularity problem for multiplicative dyadic capacities and points to Question 16.7 as a harder analogue. Chow and Yu (Chow and Yu 2026) study approximation by dyadic rationals under Cantor–Lebesgue measure; that result does not compare the two harmonic measures. Here the finite phase mesh replaces any need for a theorem on the distribution of dyadic digits of Cantor points.

# AI Usage

OpenAI Dot developed the thin-branch conductance comparison, the translated endpoint mesh, the conditional Hellinger proof, and the extension to all integer coding bases. It checked the source scope and drafted this note.

# AI Reviewers

A separate OpenAI research agent checked the original question, closed-cell conventions, the electrical and phase estimates, the martingale argument, and the extension including the powers of three.





Arcozzi, Nicola. 2026. “Dyadic Potential Theory and de Rham Functions.” <https://arxiv.org/html/2607.07344v2>.





Benjamini, Itai, and Yuval Peres. 1992. “Random Walks on a Tree and Capacity in the Interval.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 28 (4): 557–92. <https://www.numdam.org/item/AIHPB_1992__28_4_557_0/>.





Chow, Sam, and Han Yu. 2026. “On a Conjecture of Velani.” <https://arxiv.org/abs/2610.28839v2>.





Lyons, Russell, and Yuval Peres. 2013. “Probability on Trees and Networks.” <https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/lyons_peres.pdf#page=559>.





———. 2016. *Probability on Trees and Networks*. Cambridge University Press. <https://doi.org/10.1017/9781316672815>.





Mozolyako, Pavel. 2025. “Harmonic Potentials on Graphs and in Euclidean Spaces: From Discrete to Continuous.” <https://www.mathnet.ru/ConfLogos/2557/Program_014s.pdf#page=19>.




