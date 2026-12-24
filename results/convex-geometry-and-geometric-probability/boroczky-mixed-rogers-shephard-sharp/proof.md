-2.8ex -0.8ex -.2ex 1.45ex .2exStatement For convex bodies
$C,K\subset\mathbb R^d$, $K=-K$, write $V$ for mixed volume and
$P=V(C[d-1],K)$. Böröczky [@boroczky p. 123, Conjecture 6.1] asks for a
bound on $V((C-C)[d-1],K)/P$, printing the coefficient
$\sum_{k=0}^{d-1}\binom{d-1}{k}\binom d{\min(k,d-k)}$. The printed index
is inconsistent with the stated simplex equality and Theorem 6.2 in
dimensions three and four. The following stronger bound proves the
literal inequality and identifies the intended sharp constant.

::: theorem
**Theorem 1**. *For $0\le k\le d-1$,
$$V(C[k],-C[d-1-k],K)\le\binom d{\min(k,d-1-k)}P.$$ In particular,
$$\frac{V((C-C)[d-1],K)}P\le
 B_d:=\sum_{k=0}^{d-1}\binom{d-1}{k}\binom d{\min(k,d-1-k)} .$$ The
bound is sharp for a centered simplex $C$ and $K=C\cap(-C)$. For $d=1,2$
every pair attains $B_d$. For $d\ge3$ equality forces $C$ to be a
simplex; after translating $C$ and a common linear change of
coordinates, normalize to the simplex
$C=\operatorname{conv}\{e_i-\mathbf1/(d+1)\}$ in $H=\{x:\sum x_i=0\}$.
Put $N=d+1$, $r=\lfloor N/2\rfloor$, $b_i=\max_{x\in K}x_i>0$. Equality
holds exactly when for every $r$-subset $S$ of $\{1,\ldots,N\}$ there is
$x\in K$ with $x_i=b_i$ for every $i\in S$. In odd $d\ge3$, this forces
$K$ to be homothetic to $C\cap(-C)$.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exProduct inequality We use the
diagonal-product method of Kotrbatý--Mouamine [@km Proposition 3.3]. In
$\mathbb R^{2d}$ define $i_1x=(x,0)$, $i_2x=(0,x)$, $\Delta x=(x,x)$ and
$\delta(x,y)=x-y$. The product identity
$$\binom{2d}{d}V_{2d}(\Delta A_1,\ldots,\Delta A_d,L_1,\ldots,L_d)
 =V_d(A_1,\ldots,A_d)V_d(\delta L_1,\ldots,\delta L_d)$$ follows from
the determinant-one shear $(x,y)\mapsto (x,x-y)$ and mixed-volume
factorization into a subspace and its quotient. Indeed Fubini shows the
leading coefficient in $t$ of the volume of $tA+L$ with $A$ contained in
the first factor is $|A|$ times the quotient volume of $L$; polarization
in each group gives the identity. The same factorization applies to two
groups of $d$ operands in the two coordinate factors. More than $d$
operands in either factor gives zero.

Write $M_k=V(C[k],-C[d-1-k],K)$. As
$\Delta C\subset C\times C=i_1C+i_2C$, monotonicity gives
$$\begin{aligned}
 |C|M_k&=\binom{2d}{d}V_{2d}(\Delta C[d],i_1C[k],i_2C[d-1-k],i_1K)\\
 &\le\binom{2d}{d}V_{2d}((C\times C)[d],i_1C[k],i_2C[d-1-k],i_1K)\\
 &=\binom d{k+1}P|C|.
\end{aligned}$$ Only the term with $d-k-1$ copies of $i_1C$ among the
expanded product slots is nonzero. Placing the last operand $i_2K$
instead leaves the left side unchanged because $K=-K$, and gives
$\binom dk P|C|$. Dividing by $|C|>0$ proves the mixed bound. Expansion
by multilinearity proves the sum inequality. The printed constant is
larger strictly for $d\ge2$ (look at $k=d-1$); e.g. the sharp constants
are $8,26$ rather than $10,35$ in dimensions three and four.

-2.8ex -0.8ex -.2ex 1.45ex .2exSharpness and equality For $d\ge3$
equality forces $M_{d-2}=dP$. In the notation of Böröczky [@boroczky
Theorem 3.1], Minkowski asymmetry satisfies $-C\subset q(C)C+a$,
$q(C)\le d$, with equality only for simplices. Thus $M_{d-2}\le q(C)P$
proves $C$ is a simplex.

Normalize as in the theorem. For $S\subset\{1,\ldots,N\}$ let
$u_S=\mathbf1_S-(|S|/N)\mathbf1$. For $s=k+1$, the mixed area measure of
$k$ copies of $C$ and $d-1-k$ copies of $-C$ is supported exactly at the
directions $u_S$, $|S|=s$. To see this, the maximal and minimal faces of
$C$ in a nonzero direction have disjoint vertex sets of sizes $p,q$.
Positivity of their mixed face volume requires $p-1\ge k$ and
$q-1\ge d-1-k$. Since $p+q\le N$, equality holds and the two sets
exhaust the vertices. Conversely their face direction spaces span the
normal hyperplane, so the weight is positive. Permutation symmetry gives
equal weights within each size class; absorbing the common length of
$u_S$ into a constant $a_s>0$, $$M_{s-1}=a_s\sum_{|S|=s}h_K(u_S),\qquad
 P=a_1\sum_i b_i.$$ For $M=C\cap(-C)=\{x\in H:|x_i|\le1/N\}$ the support
values are $h_M(u_S)=\min(s,N-s)/N$. The support agrees with $C$ on its
facet normals, so $V(C[d-1],M)=|C|$. For $s\le N/2$,
$h_M(u_S)=h_{-C}(u_S)$; for $s\ge N/2$, $h_M(u_S)=h_C(u_S)$. The
classical simplex mixed-volume formula $V(C[j],-C[d-j])=\binom dj|C|$
(already recalled in [@boroczky Eq. (2)]) yields
$M_{s-1}(M)=\binom d{\min(s-1,d-s)}|C|$. This proves sharpness term by
term.

For general symmetric $K$, $h_K(u_S)=h_K(u_{S^c})\le\sum_{i\in S}b_i$.
When $s\le N/2$, $$M_{s-1}\le a_s\binom{N-1}{s-1}\sum_i b_i,$$ and
equality requires each corresponding $S$ to realize all its positive
coordinate maxima simultaneously. The constant is sharp by the preceding
simplex calculation. The terms $s>N/2$ follow from the complement by
symmetry. It suffices to impose this equality condition at $s=r$, since
every smaller subset extends to an $r$-subset.

The face condition is realizable exactly when the $r$ largest $b_i$ sum
to at most half their total. Necessity follows from zero coordinate sum
at each witness. For sufficiency, the symmetric body
$K=\{x\in H:|x_i|\le b_i\}$ itself contains each witness, by
distributing the required negative balancing sum among complement
coordinates. In odd dimensions $N$ is even, so every complementary pair
of $r$-subsets has equal sums; swapping indices forces all $b_i=b$.
Every balanced sign vector with coordinates $\pm b$ lies in $K$ by the
condition. These are all the vertices of the box slice: at a vertex at
most one coordinate can remain unsaturated, and the sum constraint on
the other odd number of signs forces saturation of that coordinate too.
Hence $K$ equals the whole slice. In even dimensions the face condition
is the complete characterization without requiring $K$ to equal its
maximal box slice. Dimensions one and two follow directly from symmetry
and multilinearity.

-2.8ex -0.8ex -.2ex 1.45ex .2exScope The argument is a direct adaptation
of the 2026 product proof of Godbersen's inequality, with the symmetric
argument placed in either factor. The additional symmetry gives the
sharper minimum of the two coefficients. We also give the equality
classification; the original dimension-three case of Theorem 6.2 is
recovered. The later higher-order Godbersen theorem [@fkmw] is distinct.
A limited priority search found no explicit prior treatment of this
additional symmetric parameter and its full equality family. No separate
claim on the other questions in the 1996 paper is made.

#### AI Usage.

OpenAI Dot developed the adaptation and equality proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the original
printed conjecture, the 2026 product argument, all coefficients and
equality conditions.
