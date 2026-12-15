# Superpolynomial Times for Multiple Recurrence and Convergence (2011)

## Abstract

We give an explicit family of strictly increasing superpolynomial sequences along which every multiple ergodic average of commuting transformations has the same \(L^2\) limit as along the positive integers. The sequences also preserve the limits for integer-polynomial iterates in nilpotent actions. Their consecutive ratios tend to one, but, for any prescribed \(\eta<1\), the gaps can be chosen at least a constant times \(a_n^\eta\). This answers the unrestricted question posed by Frantzikinakis in 2011. The reduction uses a fixed polynomial with two different Følner box shapes: on one it is injective and widely spaced; on the other its counting measure is nearly invariant under a shift by one.

## 1. The question and result

In §4.6 of Nikos Frantzikinakis, *Some open problems on multiple ergodic averages*, "fast growing" means \(\log a_n/\log n\to\infty\). [The first preprint](https://arxiv.org/pdf/1103.3808v1#page=19), posted 23 March 2011, asks as Problem 7 for an explicit such sequence good for multiple recurrence and convergence of powers. [The 2016 revision](https://arxiv.org/pdf/1103.3808v2#page=22), published in Bull. Hellenic Math. Soc. 60 (2016), 41–90, asks as Problem 8 for both powers and commuting transformations. Definitions 3.1 and 3.3 in the revised paper refer to mean convergence and recurrence for sets of positive measure. We answer the unrestricted formulation, which does not require the sequence to come from a Hardy field.

**Theorem.** For every \(0<\eta<1\) there is an explicitly specified strictly increasing sequence \(a_n\in\mathbb N\) such that
\[
 \frac{\log a_n}{\log n}\to\infty,\qquad
 \frac{\log a_n}{n}\to0,\qquad
 \frac{a_{n+1}}{a_n}\to1,\qquad
 a_{n+1}-a_n\ge c_\eta a_n^\eta .
\]
For any \(\ell\ge1\), any probability space \((X,\mu)\), any invertible measure-preserving transformations \(T_1,\ldots,T_\ell\) that generate a nilpotent group, any polynomials \(p_i\) taking integer values on \(\mathbb Z\), and any \(f_i\in L^\infty(\mu)\),
\[
 \lim_{N\to\infty}\frac1N\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^{p_i(a_n)}
 =
 \lim_{N\to\infty}\frac1N\sum_{n=1}^N\prod_{i=1}^\ell f_i\circ T_i^{p_i(n)}
 \quad\text{in }L^2(\mu).
 \tag{1}
\]
In particular, when \(T_i\) commute and \(A\) has positive measure, the averages of \(\mu(A\cap T_1^{-a_n}A\cap\cdots\cap T_\ell^{-a_n}A)\) converge to the same positive limit as for the positive integers. This includes powers \(T_i=T^{k_i}\) of one transformation.

The construction can also enforce \(a_n\ge H(n)\) for any nondecreasing \(H:\mathbb N\to\mathbb N\), keeping (1) and the gap lower bound, but without claiming subexponential growth or ratios tending to one. In this variant the sequence is computable whenever \(H\) is computable.

## 2. A polynomial and two Følner sequences

Write \([m]=\{1,\dots,m\}\). Fix an integer \(d\ge2\) and define
\[
  P(s,u,t)= t^{d+2}+(t^d+1)s+t^{d-1}u .
  \tag{2}
\]
Its key identity is
\[
 P(s+1,u-t,t)=P(s,u,t)+1. \tag{3}
\]
For fixed \(T_i,p_i,f_i\) as in the theorem, put \(g(k)=\prod_i f_i\circ T_i^{p_i(k)}\in L^2(\mu)\) and \(M=\prod_i\|f_i\|_\infty\), so \(\|g(k)\|_2\le M\).

**Lemma 1 (common limit).** If \((F_j)\) is any Følner sequence of nonempty finite subsets of \(\mathbb Z^3\), then
\[
 |F_j|^{-1}\sum_{(s,u,t)\in F_j} g(P(s,u,t))
 \longrightarrow \lim_{N\to\infty}N^{-1}\sum_{k=1}^N g(k)
 \quad\text{in }L^2(\mu). \tag{4}
\]

**Proof.** By [Zorin–Kranich, *Norm convergence of multiple ergodic averages on amenable groups*, Theorem 1.1(1)](https://arxiv.org/pdf/1111.7292v8#page=2), the left side of (4) has a common limit for every Følner sequence in \(\mathbb Z^3\). Indeed \(p_i\circ P\) is a conventional polynomial integer-valued on \(\mathbb Z^3\), and \(z\mapsto (f\mapsto f\circ T_i^{p_i(P(z))})\) is polynomial into the nilpotent group of Koopman operators. For each single transformation its iterated differences reduce to the ordinary additive differences of its exponent, which vanish at a finite order. The scalar-degree criterion directly preceding (4.4) in the cited §4 therefore applies (or the conventional-power examples after Thm. 4.5); the finite tuple can be put in a common filtration there. The analogous theorem in \(\mathbb Z\) gives a limit \(G\) for \(g\) along all Følner sequences. In particular,
\[
 \epsilon_L=\sup_{b\in\mathbb Z}
   \left\|\frac1L\sum_{h=1}^L g(b+h)-G\right\|_2\longrightarrow0.
 \tag{5}
\]
Otherwise a sequence of translated intervals with lengths tending to infinity and error bounded away from zero would itself be Følner and contradict the stated common limit.

To identify the limit in \(\mathbb Z^3\), choose the comparison sequence \(E_R=[R^2]^2\times[R]\), which is Følner. Let \(\nu_R\) be the distribution of \(P(s,u,t)\) when \((s,u,t)\) is uniform on \(E_R\); multiplicities of \(P\)-values are retained. The bijection \(\sigma(s,u,t)=(s+1,u-t,t)\) on \(\mathbb Z^3\) maps all but a proportion at most \((1+R)/R^2\) of \(E_R\) back into \(E_R\). For each \(t\in[R]\) the points which can leave lie in \(s=R^2\) or \(u\le t\). Hence \(|\sigma(E_R)\triangle E_R|/|E_R|\le 2(1+R)/R^2\). By (3), pushing forward the uniform laws by \(P\) gives
\[
 \|\tau_1\nu_R-\nu_R\|_1 \le 2(1+R)/R^2,
\]
where \(\tau_h\) is translation by \(h\) on \(\mathbb Z\) and \(\|\rho\|_1=\sum_k|\rho(k)|\). In fact a shift by \(h\ge1\) has difference at most \(h\|\tau_1\nu_R-\nu_R\|_1\) by telescoping. Thus (5) and the norm bound \(M\) yield, for each fixed \(L\),
\[
 \left\|\sum_k g(k)\nu_R(k)-G\right\|_2
 \le M\frac{L+1}{2}\|\tau_1\nu_R-\nu_R\|_1+\epsilon_L .
\]
Here the first term compares the original measure to the average of its shifts by \(1,\dots,L\), and the second controls the resulting averages of \(g(k+1),\dots,g(k+L)\) uniformly in \(k\). Take \(R\to\infty\) first and \(L\to\infty\) second. This compares the two common limits, proving (4). ∎

## 3. Explicit increasing enumeration and gap bound

For \(j\ge1\) define
\[
 v_j=\lfloor\sqrt j\rfloor,\qquad
 c_j=\left\lfloor 2^{v_j}\left(1+\frac{j-v_j^2}{2v_j+1}\right)\right\rfloor,
 \qquad B_j=j^4 c_j.
 \tag{6}
\]
The expression before the floor in \(c_j\) is the piecewise-linear interpolation through the values \(2^v\) at \(j=v^2\). Thus \(c_j\) is nondecreasing, \(\log B_j\sim(\log2)\sqrt j\), and \(c_{j+1}/c_j\to1\): on \([v^2,(v+1)^2]\), the relative increment of the interpolation over one step is at most \(1/(2v+1)\), while the error from flooring is at most \(O(2^{-v})\). Consequently \(B_{j+1}/B_j\to1\). Also \(B_{j+1}-B_j\ge (j+1)^4-j^4>j\), and \(B_j\ge j^4\).

Now use the Følner boxes
\[
  F_j=[j]^2\times[B_j+1,B_j+j].
\]
They are translates of \([j]^3\), so their relative symmetric difference with any fixed translate tends to zero. Enumerate their images under \(P\) in increasing order. More explicitly, for \(r,s,u\in[j]\), use the formula
\[
 a_{(j(j-1)/2)^2+(r-1)j^2+(s-1)j+u}= P(s,u,B_j+r).
 \tag{7}
\]
The lexicographic order on \((t,s,u)\) agrees with the numerical order. For fixed \(t\) in block \(j\), moving to a greater \(u\) with \(s\) unchanged adds at least \(t^{d-1}\). If \(s\) increases, the change is at least
\[
 t^d+1-(j-1)t^{d-1}\ge t^{d-1}
\]
because \(t\ge j\). Whenever \(t'>t\), even across block joins, every later value is at least \(t'^{d+2}\), and every value at \(t\) in block \(j\) is at most \(t^{d+2}+3j t^d\). Their difference is at least
\[
 (d+2)t^{d+1}-3j t^d\ge (d-1)t^{d+1}\ge t^{d-1}.
\]
Here \(d\ge2\) and \(t\ge j\). Thus (7) has no duplicate values, and if an entry \(a_n\) corresponds to a parameter \(t\), its next gap is at least \(t^{d-1}\). In the same notation \(a_n\le 4t^{d+2}\), so
\[
 a_{n+1}-a_n\ge4^{-\theta}a_n^\theta,\qquad \theta=(d-1)/(d+2).
 \tag{8}
\]
Taking \(d\) large enough that \(\theta\ge\eta\) proves the requested gap bound for all \(n\).

The first \(j\) blocks have exactly \(\sum_{i=1}^j i^3=(j(j+1)/2)^2\) entries. In a block \(j\), \(n\sim j^4/4\) and \(\log a_n\sim(d+2)(\log 2)\sqrt j\), uniformly across that block. This yields both superpolynomial and subexponential growth. Moreover \(P(s,u,t)/t^{d+2}=1+O(j/t^2)=1+o(1)\) uniformly on \(F_j\). Consecutive entries have \(t\)-ratio tending to one, including across block joins by \(B_{j+1}/B_j\to1\). Their \(a\)-ratio tends to one too.

By Lemma 1 and injectivity, the average of \(g\) on block \(P(F_j)\) converges in \(L^2\) to \(G\). Weighted means of completed blocks of sizes \(i^3\) converge to that limit: the contribution of finitely many early blocks tends to zero, and all later block errors tend to zero. For \(N\) in block \(j\), including an incomplete last block changes the normalized mean by at most
\[
 2M\,j^3\left/\sum_{i<j}i^3\right.=O(M/j).
\]
Thus convergence holds for every prefix, proving (1). Use \(p_i(k)=k\), \(f_i=1_A\) and pair (1) with \(1_A\) in \(L^2\). The [Furstenberg–Katznelson multiple recurrence theorem](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf#page=1) for commuting transformations gives positivity of the full-integer limit, hence also of the limit for \(a_n\).

Finally, to enforce \(a_n\ge H(n)\), choose each \(B_j\) recursively at least as large as the value in (6), \(H((j(j+1)/2)^2)\), and \(B_{j-1}+j\). Boxes, injection, gap bounds, the common limit and the prefix argument are unchanged. This proves the last assertion of the theorem.

## 4. Scope and comparison

The underlying convergence theorem is due to Zorin–Kranich, and multiple recurrence is due to Furstenberg–Katznelson. The proof constructs specific sequences by comparing two box shapes for a shared polynomial. For the unrestricted literal question, there is also a direct short argument: enumerate a union of widely separated intervals of increasing lengths \(1,2,\ldots\); its finite prefixes form a Følner sequence in \(\mathbb Z\), and Austin's [Thm. 1.1](https://arxiv.org/pdf/0805.0320#page=2) suffices. The polynomial construction avoids consecutive times and gives the stronger exact equality of limits for polynomial iterates in nilpotent groups. In fact the parameter boxes are Følner, but the selected time prefixes are not, by (8).

Another short construction that gives diverging gaps but not the same limit as the integers uses squares of a sparse Følner set of parameters. Zorin–Kranich gives the same limit as along all squares; polynomial recurrence then gives the original recurrence assertion. Squares do not generally have the same averages as the integers, as already seen on a cyclic rotation with a quadratic nonresidue. The specific polynomial in (2) avoids this restriction via (3).

The argument neither yields pointwise convergence nor answers the separate [Hardy-field question, §1.1.2](https://users.math.uoc.gr/~frantzikinakis/OpenProblems/Hardy.pdf#page=4). The examples \(\lfloor n^{(\log n)^b}\rfloor\) and \(\lfloor e^{n^c}\rfloor\) remain outside this construction. For context, [Kuca, *Joint ergodicity – 40 years on*, §3.7](https://arxiv.org/html/2603.18974v1#S3.SS7) discusses unresolved questions for specific smooth fast-growing examples. [Ferré Moragues and Koutsogiannis, *Furstenberg systems of certain sequences of superpolynomial growth*, Thm. 1.5](https://arxiv.org/html/2510.11957v1#Thmtheorem1.5), treats one function after a product of commuting iterates along shifted smooth sequences; it is not a norm-convergence theorem for products of several observables under a common selected time. [Frantzikinakis, Lesigne and Wierdl, *Random differences in Szemerédi's theorem and related results*, Thm. A and Remark 2.4](https://arxiv.org/pdf/1307.1922#page=3), uses a global expected selector count asymptotically larger than \(N^{1-1/(\ell+1)}\), whereas (6)–(7) give a subpower counting function. Nothing in the proof uses or disproves their results.

[Frantzikinakis, *Equidistribution of sparse sequences on nilmanifolds*, §1.2.4, Thm. 1.4 and the succeeding remark](https://arxiv.org/pdf/0810.4661v4#page=5) already produces superpolynomial random sequences with the same pointwise limits as the integers for continuous functions on nilsystems. [Frantzikinakis and Kuca, *Ergodic averages for sparse corners*, Thm. 1.1](https://arxiv.org/html/2510.27627v4), proves equality of limiting scalar correlations of three functions for Hardy-field iterates of polynomial growth under a logarithmic separation condition. Our result instead chooses deterministic times and gives norm limits for arbitrary probability-preserving nilpotent actions, but does not treat prescribed smooth times.

Searches of the question's exact wording and of superpolynomial/Følner recurrence did not turn up this precise polynomial-box construction. No claim of priority or first solution is made. The reply is confined to the stated unrestricted question; regularity assumptions in source context must be reported accurately.

## AI Usage

OpenAI Dot assisted with locating the question and its references, developing the reduction, and drafting the note.

### Primary references

- T. Austin, *On the norm convergence of non-conventional ergodic averages*, Ergodic Theory Dynam. Systems 30 (2010), 321–338. [arXiv:0805.0320](https://arxiv.org/abs/0805.0320).
- N. Frantzikinakis, *Some open problems on multiple ergodic averages*, Bull. Hellenic Math. Soc. 60 (2016), 41–90. [2011 preprint](https://arxiv.org/abs/1103.3808v1) and [2016 revision](https://arxiv.org/abs/1103.3808v2).
- N. Frantzikinakis, *Equidistribution of sparse sequences on nilmanifolds*, J. Anal. Math. 109 (2009), 353–395. [arXiv:0810.4661v4](https://arxiv.org/abs/0810.4661v4).
- N. Frantzikinakis and B. Kuca, *Ergodic averages for sparse corners*. [arXiv:2510.27627v4](https://arxiv.org/abs/2510.27627v4).
- H. Furstenberg and Y. Katznelson, *An ergodic Szemerédi theorem for commuting transformations*, J. Analyse Math. 34 (1978), 275–291. [Primary PDF](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf).
- P. Zorin–Kranich, *Norm convergence of multiple ergodic averages on amenable groups*, J. Anal. Math. 130 (2016), 219–241. [arXiv:1111.7292v8, 2013 revision](https://arxiv.org/abs/1111.7292v8).

