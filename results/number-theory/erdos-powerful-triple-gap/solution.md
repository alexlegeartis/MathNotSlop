# Erdős's Conjecture on the Span of Three Powerful Numbers (1976)

**Alexey Kravatskiy** · 15 December 2026  
Part of [Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Assisted by OpenAI Dot

## Abstract

Let $u_1<u_2<\cdots$ be the powerful positive integers. In 1976 Erdős predicted that $u_{n+2}-u_n>u_n^c$ for some fixed $c>0$. We deduce this for arbitrary, not necessarily equally spaced, triples from the moving binary-form theorem in OpenAI's $\mathit{The\ abc\ conjecture}$. A second proof from the effective truncated Vojta inequality shows that a positive rational $c$ is computable. A third argument proves the bound for every exponent below $1/11$ once the first term is sufficiently large.

## Theorem 1

There is a positive rational $c<1$, independent of $x,y,z$, such that every triple $x<y<z$ of powerful positive integers satisfies $z-x>x^c$. In particular the precise above prediction holds for every $n$.

A positive integer is powerful if every prime dividing it has exponent at least two; $\operatorname{rad}(1)=1$. Use natural logarithms.

### First proof: the moving quartic

Write $a=y-x$ and $b=z-x$. If $b>x$, the conclusion follows from $c<1$. Otherwise $2\le b\le x$. Consider
$$
F(X,Y)=XY(X+aY)(X+bY),\qquad P=(x:1).
$$
The form is primitive integral and squarefree because $0<a<b$, with $h(F)=\log\max(1,a+b,ab)\le 2\log b+\log 2$. The point is also primitive integral, $h(P)=\log x$, and $F(P)=xyz\ne0$. Consequently the truncated count in OpenAI's Theorem B is exactly $\log\operatorname{rad}(xyz)$, so it is at most
$$
\tfrac12(\log x+\log y+\log z)\le \tfrac32\log x+\log 2
$$
by powerfulness and $y,z\le2x$. The theorem with $d=1,r=4,\eta=1/4$ and $C=\max(1,C_{1,4,1/4})$ therefore gives
$$
\tfrac14\log x\le 2C\log b+J,\qquad J=\log 2+C(1+\log 2).
$$
Since $\log b\ge\log2$, any positive rational $c<\min(1,(8C+4J/\log2)^{-1})$ works strictly. No computation with finitely many unexamined triples is needed. This uses the textual Theorem B, whose authors explicitly do not claim effective error constants (lines 364–372); effectivity here comes from the independent second proof, not from assigning an unwritten value to $C$.

### Second proof: a computable bound

For every rational $\eta\in(0,1/2)$, we will compute $M_\eta$ such that for all positive integers $x<x+a<x+b$ with $2\le b\le x$,
$$
 (2-\eta)\log x\le \log\operatorname{rad}(x(x+a)(x+b))+M_\eta(1+\log b). \tag{1}
$$
There is no powerfulness hypothesis in (1).

Put $X=\mathbf P^1\times\mathbf P^1$ over $\mathbb Q$, and let $D$ be the union of the three fibers at $0,1,\infty$ in each factor. It is reduced SNC, including on the standard model over $\mathbb Z$. In the Segre embedding take $A=K_X+D=\mathcal O(1,1)$ with the same coordinate presentation. Its height is the sum of the two logarithmic projective heights with the maximum norm. Take $S=\{\infty\}$ and the product model over $\mathbb Z$ with the same six fibers. Use the four Segre monomials as generating sections for both line bundles. Use Theorem A of OpenAI's $\mathit{Vojta's\ conjecture\ and\ strong\ Bombieri--Lang}$, with degree bound one, tolerance $\epsilon=\eta/2$, and these data. It computes a proper closed $Z\supset D$ and an integer $C$.

Evaluate at $Q=((x+a:x),(x+b:x))$, with $g_1=\gcd(x,a)$, $g_2=\gcd(x,b)$. The height of $Q$ is
$\log(x+a)+\log(x+b)-\log g_1-\log g_2$.
At a prime of counted contact, one of the primitive coordinate pairs hits $0$, $1$, or $\infty$, so the prime divides $x(x+a)(x+b)ab$. Moreover primes of $ab$ not dividing $x(x+a)(x+b)$ all divide $ab/(g_1g_2)$. Thus the count is at most $R+\log(ab)-\log(g_1g_2)$, where $R=\log\operatorname{rad}(x(x+a)(x+b))$. This upper bound remains valid if the model omits any places. For $Q\notin Z$, Theorem A gives
$$
(2-\eta)\log x\le R+\log(ab)-\epsilon\log(g_1g_2)+C
 \le R+2\log b+C.
$$

Here is the elimination of the entire exceptional set, with no rational-point oracle. The map
$$
[X:A:B]\longmapsto ((X+A:X),(X+B:X))
$$
is an isomorphism from $X\ne0$ onto the product of the two finite affine charts. Substitute its Segre coordinates in the computed equations of $Z$, and choose one resulting nonzero homogeneous integral polynomial $G(X,A,B)$ of degree $m$. Such a polynomial exists since $Z$ is proper and this chart is dense. Write $G=\sum_j G_j(A,B)X^j$. For $Q\in Z$, $G(x,a,b)=0$. If at least one $G_j(a,b)\ne0$, the integer coefficient vector has entries of magnitude at most $\|G\|_1 b^m$, and the univariate Cauchy bound gives $x\le1+\|G\|_1 b^m$; a nonzero constant specialization cannot have a root. This already gives (1), since $R\ge0$. If all coefficients vanish, $a/b$ is among the finitely many rational roots in $(0,1)$ of $G_j(T,1)$ for one preselected nonzero homogeneous coefficient $G_j$. Homogeneity ensures this last polynomial is nonzero. Compute this finite list by factoring over $\mathbb Q$.

For one ratio write $a=A_0s,\ b=B_0s$, with coprime fixed integers $0<A_0<B_0$ and $s\ge1$. On $\mathbf P^1/\mathbb Q$ take the four fixed marks $\{0,-A_0,-B_0,\infty\}$, $K+D=\mathcal O(2)$, and $A=\mathcal O(1)$, with the exact degree-two and degree-one coordinate heights. Use the generating monomials of degrees two and one, respectively, and $S=\{\infty\}$. Use the standard projective-line model with the four sections after inverting the primes dividing $A_0B_0(B_0-A_0)$, which may only remove primes from the contact count. Theorem A with tolerance $\eta$ computes a finite exceptional set $Z'$ and constant $C'$. At the point $(x:s)$, let $g=\gcd(x,s)$. Its primitive coordinates are $(x/g,s/g)$, so its height is $\log x-\log g$, as $s\le b\le x$. Every counted prime divides $s x(x+A_0s)(x+B_0s)$. For primes not dividing the latter three integers, its contribution divides $s/g$, so
$$
(2-\eta)\log x \le R+\log s+(1-\eta)\log g+C'
 \le R+2\log b+C'
$$
outside $Z'$. If $(x:s)\in Z'$, compute its finitely many possible rational values by factoring equations for $Z'$. Each admissible positive finite ratio $q_0=x/s$ gives $x=q_0s\le\max(1,q_0)b$, which again suffices. These calculations use finitely many effective data. Taking an integer upper bound for the constants obtained rationally or by certified evaluation of logarithms gives the asserted $M_\eta$.

For $\eta=1/4$ and a powerful triple, (1) yields $\log x\le4[M_\eta(1+\log b)+\log2]$. Since $\log b\ge\log2$, we may compute an integer $L$ strictly exceeding $4[M_\eta(1+1/\log2)+1]$ and take $c=1/(2L)$. This handles $b\le x$ strictly; $b>x$ is again immediate. This proves computability, not a practical running time or a number $c$ displayed in this note.

## Theorem 3: an explicit asymptotic exponent

For every $0<\theta<1/11$ there is a computable threshold beyond which $z-x>x^\theta$ for every powerful triple $x<y<z$. This does not assert that $1/11$ itself is attained or optimal. The complete proof is in §3 of the [PDF](note.pdf).

Write $u=y-x$, $v=z-y$, $H=u+v$, $D=uvH$, and $g=\gcd(u,v)$. The primitive rational abc inequality bounds the product of the three squarefree kernels and gives
$d(E)\le\frac12\log D+\frac32\beta\log x+O_\beta(1)$
for $E=\mathbb Q(\sqrt x,\sqrt y,\sqrt z)$ and any fixed small $\beta>0$.

Apply OpenAI’s [three-mark corollary](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L308-L346) with containing field $E$ to
$r=(\sqrt x+\sqrt y)/(\sqrt y+\sqrt z)$. When all four relative sign patterns occur, the archimedean and finite contributions give
$h(r)\ge(\log x+\log H)/4-(\log g)/2-O(1)$.
A simple odd prime of a pair gap where the relative sign can change contributes in only half of the embeddings; the remaining primes can be charged to their gap valuations. This gives
$N(r;E)\le(\log D-\log g)/2+\log 2$.
Combining the bounds cancels the $\log g$ terms apart from a favorable error, and the ratio of the coefficients of $\log x$ and $\log H$ tends to $1/11$. The two smaller sign groups give larger limiting ratios.

## Prior scope

[Our earlier note](https://github.com/alexlegeartis/MathNotSlop/tree/a5ab6d70f1851919e74f6e8f7dfeb56d87a199e5/results/number-theory/vojta-erdos-powerful-gap) already derives the power bound for arbitrary triples via effective Vojta on the projective plane. The present note gives a shorter reduction to moving binary forms and an explicit procedure to compute a positive exponent.

* P. Erdős, “Problems and results on number theoretic properties of consecutive integers and related questions,” Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Winnipeg, 1975), Congressus Numerantium **16**, Utilitas Math., Winnipeg, 1976, pp. 25–44, specifically [printed p. 31](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=7). The formula for $u_{n+2}^{(2)}-u_n^{(2)}$ has no equal-spacing requirement. The article is published in 1976 despite the 1975 conference date.
* A. Granville, [“ABC allows us to count squarefrees”](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=6), Int. Math. Res. Not. 1998, no. 19, 991–1009, p. 996, DOI 10.1155/S1073792898000592. Its Theorem 7 shows that the span tends to infinity under classical abc by treating two fixed offsets, which need not be equally spaced. It does not give the predicted power lower bound.
* T. Feng et al., [“Semi-autonomous mathematics discovery with Gemini: A case study on the Erdős problems”](https://arxiv.org/pdf/2601.22401v3#page=22), arXiv:2601.22401v3 (2026), Remark 4.2, records finiteness for every fixed span under classical abc.
* M. R. Murty and H. Pasten, [“Counting squarefree values of polynomials with error term”](https://people.math.harvard.edu/~hpasten/preprints/SqfErrIJNT.pdf#page=2), Int. J. Number Theory **10** (2014), 1743–1760, Theorem 1.2. Applied to $X(X+a)(X+b)$, their classical-abc estimate gives $b\gg(\log x)^{1/(2\beta)}$ for powerful triples, for their degree-three constant $\beta>0$. The height cost is $\exp(O(b^{2\beta}))$ rather than a power of $b$.
* R. van Rijn, [“Erdős Problem 943 and the Asymptotics of Square-Full Triples”](https://hexagonmath.org/2612.02061v1), 14 Dec. 2026, uses products of marked lines to count pairs with a prescribed sum or difference, not to exclude three powerful integers of small span.
* T. H. Chan, [“A note on powerful numbers in short intervals”](https://arxiv.org/pdf/2207.08874#page=6), Bull. Aust. Math. Soc. **108** (2023), no. 1, 99–106, §5, DOI 10.1017/S0004972722000995. Chan's abc argument for excluding sufficiently small three-term APs uses $xz+d^2=y^2$, inapplicable without equal gaps. The logarithmic short-interval counting theorem is a different conclusion. [“Arithmetic Progressions Among Powerful Numbers”](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf), J. Integer Seq. **26** (2023), Article 23.1.1, Theorem 2, improves the optimal common-difference exponent (conditional lower bound, unconditional upper construction).
* OpenAI, [“The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions”](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L238-L274), 14 Dec. 2026, Theorems 1.1 and 1.2: excludes common difference $1$ and $2$ altogether and gives strong quantitative bounds for AP common difference. See [§1, lines 345–349](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L345-L349), explicitly distinguishing the p. 31 prediction from the equal-gap estimate. We use neither its step exclusion nor its finite certificates.
* OpenAI, [“The abc conjecture”](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L172-L197), 11 Dec. 2026, Theorem B, exact primitive normalization. [Lines 364–372](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L364-L372) explicitly leave error-constant effectivity unclaimed.
* OpenAI, [“Vojta's conjecture and strong Bombieri–Lang”](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L283), 11 Dec. 2026, Theorem A. We use the published theorem with the finite input presentations explicitly specified.

The separate question of whether infinitely many triples of consecutive terms of the powerful-number sequence are arithmetic progressions is not addressed. We do not determine the optimal exponent.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) searched the literature, developed the arguments, and drafted the note. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot agent (Astra 6.3, Max reasoning) checked the first two reductions. Another Astra 6.3 agent (Max reasoning) reviewed the third argument, sharpened the exponent, and compared it with earlier results.
