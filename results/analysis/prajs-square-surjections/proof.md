# The question

Problem 8 of (Charatonik and Prajs 2000) asks whether two metric continua can admit a continuous surjection between their Cartesian squares but no continuous surjection between the factors. Prajs’s list dates the question to 1995 (Prajs, n.d.). The 2000 paper reports an example due to Morayne for locally compact *noncompact* connected spaces.

# A surjection between the squares

Write $D=\mathbb Z[1/2]$, and set $V=\{e_1,e_2,e_3,e_1+e_2,e_1+e_3,e_2+e_3\}$. Assign distinct odd primes $p_v$ to these six vectors and put $D_v=\mathbb Z[1/2,1/p_v]$. Define subgroups of $\mathbb Q^3$ by $$A=D^3+\sum_{v\in V}D_v(v^\perp\cap\mathbb Z^3),
 \qquad B=D^3+\sum_{v\in V} D_vv .$$ Let $X=\widehat A$, $Y=\widehat B$ be their Pontryagin duals. Both are compact connected and metrizable: each is an inverse limit of 3-tori, dual to an increasing sequence of finitely generated subgroups containing $\mathbb Z^3$.

Every homomorphism $h:B\to A$ extends to a rational matrix $M$. For $v\in V$, the vector $Mv$ is divisible by every power of $p_v$ in $A$. The functional $w\mapsto v^\top w$ takes $A$ into rationals with denominator prime to $p_v$, since it annihilates the corresponding summand. Thus $v^\top Mv=0$. The six equations say $M^\top=-M$, so $M$ is singular. Conversely, every integral skew-symmetric $3\times3$ matrix maps $B$ into $A$, as it sends each $v$ to an integral vector perpendicular to $v$.

Regroup the coordinates of two copies of $\mathbb Q^3$ into three successive vectors $x,y,z\in\mathbb Q^2$. Put $E=\mathrm{diag}(1,-1)$ and $F=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The matrix $$T=\begin{pmatrix}0&F&-E\\-F&0&I\\E&-I&0\end{pmatrix}$$ maps $B^2$ into $A^2$, because in the two-copy ordering its four component matrices are integral and skew-symmetric. A kernel vector satisfies $z=Fx,\ y=Ex,\ (FE-EF)x=0$. The commutator is invertible, so $T$ is injective. Duality gives a surjection $X^2\to Y^2$.

# No continuous surjection between the factors

A continuous circle map $q:X\to S^1$ normalized at $0$ has a unique factorization $q=\chi\exp(2\pi i u)$ with $\chi$ a character and $u:X\to\mathbb R$ continuous, $u(0)=0$. For existence, approximate $q$ uniformly within $1/2$ using a polynomial in characters and their conjugates. These characters belong to one torus stage. The polynomial is nonzero there since the stage projection is onto. After circle normalization it differs from $q$ by a circle map avoiding $-1$, which has a continuous argument. The torus map itself has an integer-degree character and a continuous real lift of the remaining factor. Adjust the combined lift at $0$. For uniqueness, a character with a zero-based real lift has additive lift: the difference $u(x+y)-u(x)-u(y)$ is a continuous integer on connected $X^2$ and vanishes at $(0,0)$. Compactness makes an additive real lift zero.

Given a continuous $f:X\to Y$, translate to arrange $f(0)=0$. Taking the character part of $b\circ f$ for each character $b\in B$ yields a homomorphism $B\to A$. This has a nonzero kernel element $b$ by the skew-matrix argument, and its kernel contains $Db$ by 2-divisibility and torsion-freeness. Duality gives a surjection $\pi:Y\to\widehat{Db}$, the dyadic solenoid. All coordinates of $\pi f$ have real lifts $u_n$ vanishing at zero. Connectedness and the bonding maps give $2u_{n+1}=u_n$. On the fibre over 1 in the first circle coordinate, $u_0$ must be an integer. It is bounded, and each integer value determines every other coordinate. Thus the image meets this infinite fibre in only finitely many points. Hence neither $\pi f$ nor $f$ is onto.

# Related work

The distinction between the compact statement and the noncompact example is explicit in the primary source. The Topology by Example catalogue records this exact compact question as TBE-OP-2523 (“Topology by Example: TBE-OP-2523,” n.d.); targeted literature and Left to Solve searches did not locate an earlier compact construction. The square argument uses the classical phenomenon that a singular matrix space can contain an invertible matrix after matrix-valued amplification.

# AI Usage

OpenAI Dot developed the localized groups and the dyadic-solenoid obstruction, checked the exact primary scope, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the prime-divisibility constraints, the square-map block kernel, the character factorization, and the obstruction for continuous maps, not just homomorphisms.





Charatonik, Janusz J., and Janusz R. Prajs. 2000. “Several Old and New Problems in Continuum Theory.” *Topology Proceedings* 25: 31–41. <https://topology.nipissingu.ca/tp/reprints/v25/tp25203.pdf#page=7>.





Prajs, Janusz R. n.d. “Open Problems in Continuum Theory.” <https://web.mst.edu/_disabled/continua/Number1.html>.





“Topology by Example: TBE-OP-2523.” n.d. <https://topologybyexample.com/problems/tbe-op-2523.html>.




