# Finite equational determination of sine, exponential and exact real decoding (2004)

Alexey Kravatskiy

## Statement

In Problem 14 of the 2004 Colorado problem list [Bergman, ed. (2006), preprint p. 7](https://math.berkeley.edu/~gbergman/papers/WTq.pdf#page=7), McNulty asks whether a finite system of continuous operations on the real line, determined up to topological algebra isomorphism by finitely many identities, can contain addition, subtraction, multiplication, the constant $1$, and the ordinary sine (or exponential). He also asks whether such a system can contain two continuous unary decoding functions $F,G$ with $(F,G)(\mathbb R)=\mathbb R^2$. Both requests allow auxiliary operations.

**Theorem.** There is a finite signature and a finite set of identities having, up to topological algebra isomorphism, exactly one model on the real line. Its operations include those of the usual real ring, the ordinary sine, cosine and exponential, and continuous unary operations $F,G$ with $(F,G)(\mathbb R)=\mathbb R^2$.

## Standardizing the ring

We start with a finite equational basis for commutative rings with unit, including $0$, $1$, additive inverse, and the identity $d(x,y)=x+(-y)$ for binary subtraction. The resulting continuous ring on the underlying space $\mathbb R$ is unique up to topological ring isomorphism, as proved by Taylor [Taylor (2006), Lemma 5.1](https://math.colorado.edu/~wtaylor/proofs.pdf). Here is the argument.

Write the given addition as $\oplus$, multiplication as $\odot$, and neutral elements as $o,e$. Since the underlying space has more than one point, $o\ne e$. Reverse the order if necessary so that $o<e$. Every nonidentity translation has no fixed point, whereas a decreasing homeomorphism of the line has a fixed point. Thus every translation is increasing. For $a>o$, the positive integer multiples of $a$ increase without bound: a finite limit $L$ would satisfy $L\oplus a=L$. Negative multiples are similarly unbounded below. The $n$-fold addition map is continuous, strictly increasing, and takes the unbounded sequence of integer multiples of $e$ to integer multiples of $ne$, so it is onto and has a continuous inverse. Rational multiples of $e$ are therefore uniquely defined and form a copy of the rational ring by distributivity.

The positive elements $e/2^j$ decrease to $o$ by continuity of doubling. For any $a<b$, choose such an element $h$ with $a\oplus h<b$. The first integer multiple of $h$ greater than $a$ is at most $a\oplus h$. This proves density of rational multiples. The order isomorphism $qe\mapsto q$ extends uniquely to a homeomorphism of the real lines by order completeness. Continuity extends the additive and multiplicative identities from rational pairs to all pairs. Thus we may henceforth work in the usual real coordinates, with standard ring operations. Introduce the constant $r$ with identity $2r=1$; rational factors $1/2,1/4$ below mean the ring terms $r,r^2$.

## Unscaled sine and exponential

Introduce unary operation symbols $S,C,U,V,E,W$ and impose
$$
\begin{aligned}
&S(0)=0,\qquad C(0)=1,\\
&S(x+y)=S(x)C(y)+C(x)S(y),\\
&C(x+y)=C(x)C(y)-S(x)S(y),\\
&xU(x)=S(x),\qquad U(0)=1,\\
&xV(x)=C(x)-1,\qquad V(0)=0,\\
&E(0)=1,\qquad E(x+y)=E(x)E(y),\\
&xW(x)=E(x)-1,\qquad W(0)=1 .
\end{aligned}
$$
All identities are universally quantified. For nonzero $h$, the addition equations give
$$
\begin{aligned}
\frac{S(x+h)-S(x)}h&=S(x)V(h)+C(x)U(h),\\
\frac{C(x+h)-C(x)}h&=C(x)V(h)-S(x)U(h).
\end{aligned}
$$
Continuity of $U,V$ at zero yields $S'=C$ and $C'=-S$. The initial conditions give $S(x)=\sin x$, $C(x)=\cos x$, with the ordinary unscaled argument. Similarly,
$$
\frac{E(x+h)-E(x)}h=E(x)W(h)
$$
implies $E'=E$, hence $E(x)=\exp x$. The three auxiliary functions are determined away from zero by their quotient identities and at zero by their prescribed values. The standard functions and their continuously extended divided differences satisfy every identity. Consequently the entire expansion, not just its reduct, is uniquely determined.

## Exact decoding

### Finite identities for a square-filling curve

Introduce $P$ with $P(x^2)=x^2$ and $P(-x^2)=0$, uniquely determining $P(x)=\max(x,0)$. This positive-part construction is already in Taylor [Taylor (2006), Theorem 8.1](https://math.colorado.edu/~wtaylor/proofs.pdf). Put $D(x)=P(x)-P(x-1)$, a term mapping the line onto $[0,1]$; it clamps its argument to that interval.

Use two scalar unary symbols $h_1,h_2$ and write $H=(h_1,h_2)$ merely as shorthand. Define four affine polynomial maps by
$$
\begin{aligned}
T_0(u,v)&=(v/2,u/2),\\
T_1(u,v)&=(u/2,(v+1)/2),\\
T_2(u,v)&=((u+1)/2,(v+1)/2),\\
T_3(u,v)&=(1-v/2,(1-u)/2).
\end{aligned}
$$
Impose the identities
$$
\begin{aligned}
&H(x)=H(D(x)),\qquad H(0)=(0,0),\qquad H(1)=(1,0),\\
&H((D(x)+j)/4)=T_j(H(D(x))),\qquad j=0,1,2,3.
\end{aligned}
$$
Each pair equality stands for two scalar identities. Since $D$ maps onto $[0,1]$, these are the usual four quarter-interval recursions for a Hilbert curve, with constant extension off the interval.

For existence, equip the space of continuous maps $k:[0,1]\to[0,1]^2$ with endpoints $(0,0),(1,0)$ with the supremum metric induced by the maximum norm. This is a nonempty complete metric space. Send $k$ to the function defined by
$$
(\mathcal Lk)((t+j)/4)=T_j(k(t)),\quad 0\le t\le1,\quad 0\le j\le3.
$$
At the three internal boundaries the adjacent images agree, respectively at $(0,1/2)$, $(1/2,1/2)$ and $(1,1/2)$. The extreme endpoints are preserved. Each $T_j$ maps the square into itself and contracts distances by a factor $1/2$, so $\mathcal L$ is a contraction. Its unique fixed point $H_0$ extends continuously to the line by $H(x)=H_0(D(x))$.

For uniqueness among arbitrary continuous real-valued candidate coordinates, let $H,H'$ be two solutions and let $M$ be the maximum of $\|H(t)-H'(t)\|_\infty$ over $[0,1]$. The recursions bound the difference on every quarter by $M/2$, hence $M=0$. Clamping then gives equality on the entire line. There is no need to impose a separate range constraint.

To check surjectivity, write $K=H_0([0,1])$. This is a nonempty compact set and $K=\bigcup_{j=0}^3T_j(K)$. The four images of the square under the $T_j$ are its four closed subsquares. For every $y$ in the square, repeatedly choose subsquares containing it to obtain a sequence $j_1,j_2,\ldots$ such that
$$
y\in T_{j_1}\cdots T_{j_m}([0,1]^2)\qquad(m\ge1).
$$
For any fixed $z\in K$, the point $T_{j_1}\cdots T_{j_m}(z)$ belongs to $K$ and is within distance $2^{-m}$ of $y$. Closedness gives $y\in K$. Thus $K=[0,1]^2$.

### Extension to the plane

Introduce continuous unary operations $L,T$ with the identities
$$
\begin{aligned}
&L(x+1)=L(x)+1,\qquad L(D(x))=P(2D(x)-1),\\
&T(x+1)=T(x),\qquad T(D(x))=2D(x)-2P(2D(x)-1).
\end{aligned}
$$
On $[0,1]$, the first function is zero up to $1/2$ and then equals $2t-1$; the second is $2t$ up to $1/2$ and then $2-2t$. Their endpoint values are compatible with the respective translation identities, which extend them uniquely and continuously to all real arguments.

Finally introduce $F,G$ by
$$
F(x)=L(x)(2h_1(T(x))-1),\qquad
G(x)=L(x)(2h_2(T(x))-1).
$$
For each positive integer $n$, on $[n,n+1/2]$ we have $L(x)=n$ and $T(x)=2(x-n)$. Square surjectivity therefore gives
$$
\{(F(x),G(x)):n\le x\le n+1/2\}=[-n,n]^2.
$$
These squares exhaust $\mathbb R^2$. Both $F$ and $G$ are continuous and uniquely specified by identities. All symbols introduced in the proof have unique continuous realizations after ring standardization. The union of the displayed finite lists and a finite ring basis proves the theorem.

## Relation to previous work

Taylor's real-ring standardization, positive-part operation, and finite determination of the scaled sine $\sin(\pi x/2)$ precede this work [Taylor (2006)](https://math.colorado.edu/~wtaylor/proofs.pdf). McNulty's 2008 paper gives a finite determination result with the scaled sine and auxiliary operations, and uses an approximate decoding construction [McNulty (2008), Theorem 0, Sections 3–4](https://people.math.sc.edu/mcnulty/preprints/hilbert.pdf). The derivative normalization above instead fixes the unscaled sine and exponential by explicit finite identities, and the decoding pair has exact joint surjectivity. The underlying square-filling curve is classical [Hilbert (1891)](https://doi.org/10.1007/BF01199431); the construction here enforces the curve and its extension by finite identities, with uniqueness of every auxiliary operation.

## AI Usage
The mathematical construction and initial proof were developed with OpenAI Dot (Astra).

## AI Reviewers
An independent OpenAI Dot (Astra) reviewer checked the original question, the full equational presentation, all uniqueness and surjectivity arguments, and the relationship to the cited prior results.
