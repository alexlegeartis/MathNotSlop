# Original questions

A *fibre* meets every inclusion-maximal antichain. Write $f(D)$ for the least size of a fibre and $p(D)$ for the largest number of pairwise disjoint maximal antichains. At Oberwolfach in 1991, Duffus asked for $c$ such that $f(B_n)=\Theta(c^n)$ (Duffus 1991, 17). Duffus and Sands subsequently conjectured that every finite distributive lattice $D$ satisfies $f(D)\ge |D|^\beta$ for an absolute $\beta>0$ (Conjecture 1), and $p(D)\ge |D|^c$ for an absolute $c>0$ (Conjecture 4) (Duffus and Sands 2001, 339, 349). The 1987 Lonc–Rival conjecture on the exact minimum fibre size in $B_n$ (Lonc and Rival 1987) is not addressed here.

Their Conjecture 2(a) asks whether $f(D)\leq f(M)$ for every sublattice $D$ of a distributive lattice $M$ (Duffus and Sands 2001, 339). This separate monotonicity assertion is false; we do not address Conjecture 2(b), Conjecture 2(c), or Conjecture 3.

**Theorem 1**. *For every finite distributive lattice $D$ of size $N$, $$f(D)^3+f(D)\ge 2N,\qquad p(D)\ge C N^{1/17}$$ for an absolute $C>0$. In particular $f(D)\ge N^{1/3}$, and $p(D)\ge N^c$ for some absolute $c>0$. For $n\ge1$, $$f(B_n)\bigl(f(B_n)+1\bigr)\ge 2^n-2,\qquad
 f(B_n)\le 2^{\lfloor n/2\rfloor}+2^{\lceil n/2\rceil}-1 .$$*

# Maximal antichains avoiding prescribed ideals

By Birkhoff’s representation, $D=J(P)$ for a finite poset $P$, where $J(P)$ is the family of downsets ordered by inclusion. Let $m=|P|$, $w=\operatorname{width}(P)$. The $m+1$ cardinality ranks are disjoint maximal antichains in $D$, since every ideal lies on a chain passing through all ranks. Also, taking maximal elements bijects ideals with antichains of $P$.

Fix $q\in P$ and a nonempty antichain $T$ of elements incomparable with $q$. Let $W$ be an inclusion-maximal intersecting family on $2^T$, requiring nonempty intersection even for a repeated member. It is upward closed and contains exactly one of each complementary pair: for a nonempty $X\notin W$, maximality supplies a member disjoint from $X$, so $T\setminus X\in W$; the empty set loses and $T$ wins. For each inclusion-minimal $U\in W$ form the ideals $$a_U=\mathord{\downarrow}U,\qquad b_U=P\setminus\mathord{\uparrow}U .$$ Together they are an antichain. Within either type, containment would imply containment between minimal members of $W$, by restriction to $T$. The containment $a_U\subseteq b_V$ would force $U\cap V=\varnothing$; the reverse type of containment is ruled out by $q\in b_V\setminus a_U$. They constitute a maximal antichain: if $I\cap T$ wins, the ideal $I$ contains some $a_U$; otherwise $T\setminus I$ wins and $I$ is contained in some $b_U$. Its size is at most $2^{|T|+1}$.

Let $S\subseteq J(P)$ be a set of forbidden ideals. List all antichains $U$ of elements incomparable with $q$ such that $a_U\in S$ or $b_U\in S$. There are at most $|S|$ such codes. Indeed a forbidden ideal not containing $q$ can be only of type $a_U$, and determines $U$ as its maximal elements. If it contains $q$, it can be only of type $b_U$ and determines $U$ as the minimal elements of its complement.

If $T$ is not the union of two listed codes (repetition allowed), the complements in $T$ of all listed codes contained in $T$ form an intersecting family. Extend it to a maximal intersecting family $W$ on $T$; every listed code contained in $T$ then loses. The resulting maximal antichain misses $S$. Thus at most $\binom{|S|+1}{2}$ supports $T$ fail this avoidance test. In particular, if there are $H>0$ admissible supports of size at most $t$ for one $q$, repeatedly construct disjoint antichains, taking $S$ to be their union. At termination, $k$ antichains have been used and $$H\le \binom{|S|+1}{2}\le |S|^2\le k^2\,2^{2t+2},
 \qquad p(D)\ge 2^{-t-1}\sqrt H.                         \tag{1}$$

# Fibre size

For $m>0$, some $q$ lies in at least $(N-1)/m$ nonempty antichains of $P$, by counting incidences with the $N-1$ nonempty antichains. Removing $q$ from these gives at least $(N-1)/m-1$ nonempty admissible supports. A fibre $S$ cannot be avoided on any support. Since $m+1\le f=f(D)$, the code bound gives $$N-1\le m\left(1+\binom{f+1}{2}\right)
 \le (f-1)\left(1+\binom{f+1}{2}\right)=\frac{f^3+f-2}{2}.$$ The case $m=0$ has $N=f=1$. For $B_n$, the representing $P$ is an $n$-element antichain, and each $q$ has exactly $2^{n-1}-1$ admissible supports. This proves the claimed lower bound. For the upper bound, fix $X\subseteq[n]$ of size $\lfloor n/2\rfloor$. Every maximal antichain has an element comparable with $X$, so the subsets and supersets of $X$ form the stated fibre. The resulting exponential base is $\sqrt2$.

# Disjoint packing

Equation (1) with the $q$ just selected gives $p(D)\ge 2^{-w-1}\sqrt{(N-1)/m-1}$ when the radicand is positive. For a separate width bound, take $q$ in a largest antichain of $P$ and use as supports all $t=\lfloor(w-1)/5\rfloor$-subsets of its other elements. For $w\ge6$, (1) and Stirling’s formula yield $$p(D)\ge 2^{-t-1}\sqrt{\binom{w-1}{t}}
 \ge C_1 w^{-1/4}2^{w(h(1/5)/2-1/5)},$$ where $h(x)=-x\log_2x-(1-x)\log_2(1-x)$ and $C_1>0$ is absolute. Here $h(1/5)/2-1/5=\frac12\log_2(5/4)>1/7$, since $(5/4)^7>4$. Absorbing the polynomial factor and the finitely many smaller widths gives $p(D)\ge C_2\,2^{w/7}$.

For $N\ge16$, if $m\ge N^{1/17}$, use the $m+1$ ranks. If $w\ge (7/17)\log_2 N$, use the width bound. Otherwise $(N-1)/m-1\ge N/(2m)$, and (1) gives $$p(D)\ge \frac1{2\sqrt2}2^{-w}\sqrt{N/m}
 \ge \frac1{2\sqrt2}N^{1/17}.$$ Adjust $C$ for the finitely many smaller $N$. For all sufficiently large $N$, this bound is at least $N^{1/34}$; on the remaining $N>1$, use $p(D)\ge2$ and reduce the exponent $c$ if necessary. This proves the literal no-prefactor conjecture.

# Minimum fibre size can increase in a sublattice

Use binary masks for subsets of $\{0,\ldots,5\}$, with bit $j$ of value $2^j$; inclusion is bitwise inclusion. Let $M$ be the ideal lattice of the poset generated by $0<2,\ 1<2,\ 0<3$ on its first five points with $5$ above all five. The lattice $D$ is obtained by adding $1<3$ to the underlying poset. Its ideal lattice is a sublattice of $M$, with union and intersection the operations in both. Explicitly, $$M=\{0,1,2,3,7,9,11,15,16,17,18,19,23,25,27,31,63\},
 \qquad D=M\setminus\{9,25\}.$$

The eight-element family $F=\{0,1,7,9,15,25,31,63\}$ is a fibre of $M$. Indeed, a maximal antichain $A$ disjoint from $F$ would have to contain a mask comparable to each of $7,9,15,25$. The possible choices in $M\setminus F$ are respectively $$\{2,3,23\},\quad \{11,27\},\quad \{2,3,11\},\quad \{16,17,27\}.$$ If $27\in A$, all three choices for $15$ are below $27$, a contradiction. Otherwise $11\in A$ to cover $9$, which rules out $2,3$ and forces $23\in A$ to cover $7$. Now $16,17$ lie below $23$, and $27$ lies above $11$, so no choice for $25$ remains. Thus $f(M)\leq8$.

For the converse bounds the following rows give pairwise disjoint maximal antichains within each lattice: $$\begin{array}{c|l}
M & \{0\},\{15,16\},\{2,9,17\},\{1,18\},\{11,23,25\},\{7,27\},\{31\},\{63\}\\
D & \{0\},\{3,16\},\{2,17\},\{1,18\},\{15,19\},\{11,23\},\{7,27\},\{31\},\{63\}.
\end{array}$$ For each brace, its masks are pairwise incomparable and every mask of the corresponding lattice is comparable to at least one listed mask in that brace. These claims can be checked directly against the displayed lattice lists by the rule $a\subseteq b$ iff $\operatorname{bitand}(a,b)=a$. Thus $f(M)\geq8$ and $f(D)\geq9$. The masks of $D$ comparable to $7$ are $\{0,1,2,3,7,15,23,31,63\}$; a comparability neighbourhood meets every maximal antichain, so $f(D)\leq9$. This proves $$f(D)=9>8=f(M).$$ Taking disjoint ordinal sums of $k$ copies preserves distributivity and the sublattice inclusion and adds the fibre numbers, since each maximal antichain stays in one summand. In particular, the additive deficit in the proposed inequality is unbounded.

# Related work

Duffus, Sands and Winkler (Duffus, Sands, and Winkler 1990) used majority antichains and obtained exponential packings in $B_n$. Duffus and Sands (Duffus and Sands 2001, sec. 2 and 4) use splitting to lift maximal antichains and report Łuczak’s Boolean fibre bound $\Omega(2^{n/3})$. They obtain $2^{\Omega(\sqrt{\log N})}$ for general distributive lattices and record the earlier $1.0674422^n$ Boolean packing. The distinction here is choosing a maximal intersecting family to avoid already used ideals and counting failed supports by two-code unions. The chain-length conditions for a fixed-size packing in (Duffus and Sands 2010) concern a different hypothesis. Dagan et al. (Dagan et al. 2019, sec. 7.2 of the author manuscript) record the previous Boolean fibre bounds in their discussion of dyadic hitters.

# AI Usage

OpenAI Dot identified the four source questions and developed the flexible intersecting-family lift, the forbidden-code union count, and the fibre and packing bounds. It checked the source wording and searched the later literature and public problem indexes for overlap.

The system also searched small ideal lattices for Conjecture 2(a), then reduced the counterexample to four local comparability checks and two explicit antichain packings.

# AI Reviewers

An independent OpenAI agent checked the lift and maximality, the one-code-per-forbidden-ideal count, the two-set obstruction, the fibre arithmetic, and the three-regime packing bound against the historical formulations.

An independent OpenAI reviewer checked the original sublattice formulation, closure under both operations, the antichain certificates, and the fibre-cover argument.

## References

Dagan, Yuval, Yuval Filmus, Ariel Gabizon, and Shay Moran. 2019. “Twenty (Short) Questions.” *Combinatorica* 39 (3): 597–626. <https://doi.org/10.1007/s00493-018-3803-4>.

Duffus, Dwight. 1991. “Problem on the Minimum Fibre Size in the Boolean Lattice.” Problem Session, *Kombinatorik geordneter Mengen*, Oberwolfach Tagungsbericht 43/1991. <https://oda.mfo.de/bitstream/handle/mfo/579/full-text.pdf?isAllowed=y&sequence=1#page=17>.

Duffus, Dwight, and Bill Sands. 2001. “Minimum Sized Fibres in Distributive Lattices.” *Journal of the Australian Mathematical Society* 70 (3): 337–50. <https://doi.org/10.1017/S144678870000238X>.

———. 2010. “On the Size of Maximal Chains and the Number of Pairwise Disjoint Maximal Antichains.” *Discrete Mathematics* 310 (21): 2883–89. <https://doi.org/10.1016/j.disc.2010.06.035>.

Duffus, Dwight, Bill Sands, and Peter Winkler. 1990. “Maximal Chains and Antichains in Boolean Lattices.” *SIAM Journal on Discrete Mathematics* 3 (2): 197–205. <https://doi.org/10.1137/0403017>.

Lonc, Zbigniew, and Ivan Rival. 1987. “Chains, Antichains, and Fibres.” *Journal of Combinatorial Theory, Series A* 44 (2): 207–28.

