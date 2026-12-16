# Prime divisors of stable quadratic orbits (Jones, 2006)

**Alexey Kravatskiy**

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

This is a proof via reduction to the December 2026 OpenAI theorem. It is not a Lean formalization.

## Original question and exact result

Write $P(f,a_0)$ for the primes dividing at least one nonzero term of the orbit of $a_0$, and $D$ for natural density among primes. A quadratic is *stable* if all of its positive iterates are irreducible over $\mathbb Q$, and *critically infinite* if its finite critical point has an infinite orbit.

> Let $f\in\mathbb Z[x]$ be quadratic, and suppose that $f$ is stable and critically infinite. Then $D(P(f,a_0))=0$ for all $a_0\in\mathbb Z$.
>
> Rafe Jones, [Conjecture 5.7, first version, p. 20 (2006)](https://arxiv.org/pdf/math/0612415v1#page=20).

This includes nonmonic integral quadratics. The same question appears as Conjecture 4.7 in the [journal version](https://doi.org/10.1112/jlms/jdn034) and as [Conjecture 8](https://arxiv.org/pdf/2605.21666v1#page=9) in Jones's archival 2007 survey.

**Theorem.** Under those hypotheses, for every $a_0\in\mathbb Z$ the rational primes dividing a nonzero term of $a_0,f(a_0),f^2(a_0),\ldots$ have natural density zero among the primes. More precisely, the arboreal image has finite index in the full binary-tree automorphism group; one can compute a finite depth $N$ after which all the spherically maximal kernels occur. Its fixed-point proportions at level $N+t$ are at most $2/(t+2)$ and asymptotic to $2/t$. There is also the unconditional prime-count bound
\[
  \#\{p\le x:\ p\mid f^i(a_0)\ne0\text{ for some }i\ge0\}
    \ll_{f,a_0} \frac{\pi(x)}{\log\log\log x}
\]
as $x\to\infty$; no GRH is used. The prime-count estimate is not a power-saving in $x$.

## 1. Reduce to the monic integral case and obtain new valuation-one primes

For $f=aX^2+bX+c$, conjugate by $X\mapsto aX$ to $F=X^2+bX+ac$. This conjugacy preserves simplicity, stability and wandering of the critical point, and $F^i(aa_0)=a f^i(a_0)$. Prime divisors of $a$ are the only possible difference. Take $f=X^2+bX+c$ henceforth and let $\gamma=-b/2$, $u_j=f^j(\gamma)$, $v_j=f^j(0)$. These terms lie in $\mathbb Z[1/2]$. For $j\ge1$ they are nonzero: a zero would be a rational root of the irreducible polynomial $f^j$ of degree $2^j$. The only possible zero of the integer orbit under consideration is its initial term, e.g. $a_0=0$; consistently with Jones, it is omitted. Every root of every $f^k$ is simple: otherwise the chain rule would put $\gamma$ on a positive-iterate backward orbit of zero, so some $u_j=0$.

For all sufficiently large $n$ there is an odd prime $p$ with
\[
 v_p(u_n)=1,\qquad v_p(u_i)=0\quad(1\le i<n). \tag{1}
\]
The shortest proof applies Gratton–Nguyen–Tucker, [Theorem 1.2 and Corollary 1.4 with Remark 1.5](https://arxiv.org/pdf/1208.2989#page=2), to target zero and start $f(\gamma)$, using the rational $abc$ theorem in the [OpenAI release pinned at d8a83e95f278](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf). The nonzero terms are a wandering orbit and the preceding simple-root argument checks the dynamical-ramification hypothesis. Any finite set of primes excluded or added by conventions at time zero can be discarded after finitely many levels. This uses the already known proof strategy, not a new inference architecture: the original Jones discussion specifies sufficiency of new odd-parity prime divisors, the archival [Conjecture 22 discussion, p. 17](https://arxiv.org/pdf/2605.21666v1#page=17) states the related implications, and Gratton–Nguyen–Tucker discuss the Galois application in Remark 6.2.

Here is a direct and effective rational specialization of the valuation-one argument (compare [Juul et al., Propositions 11–12](https://arxiv.org/pdf/1804.06053v2#page=6)). In [OpenAI's effective truncated Vojta theorem, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L279), take $X=\mathbb P^1_{\mathbb Q}$, $D=(f^3=0)$ of degree eight with simple geometric points, the line bundle $\mathcal O(1)$, rational points ($r=1$) and error $1/2$. This divisor is simple normal crossings on the curve. Enlarge $S$ to contain 2 and the primes dividing the discriminant of $f^3$. For $x=u_{n-3}$, $h_{K_X+D}(x)=6h(x)+O(1)$, the discriminant term is zero, and $N_S^{(1)}(D,x)$ is precisely
\[
 N=\sum_{\substack{p\notin S\\v_p(u_n)>0}}\log p,
\]
because $x$ is $S$-integral and the model is monic with discriminant a unit at good primes. The constants for these height choices can be taken computable by using the elementary projective height and fixed divisor comparisons. The theorem gives a computable constant $C$ and finite proper exceptional subset $Z$ such that outside $Z$ and the divisor
\[
 N\ge (11/2)h(x)-C .
\]
An effective upper bound for rational-point heights of $Z$ follows from the coefficients of any nonzero defining homogeneous polynomial; infinity has height zero. No orbit can lie in $D$ because $u_n\ne0$.

For $R=2(1+|b|+|c|)$ put $C_h=2\log R$. Directly $|h(f(x))-2h(x)|\le C_h$: if $x=A/B$ is reduced, $B>0$, then the new denominator is $B^2$ since the numerator is congruent to $A^2$ at every prime divisor of $B$. For $|A|\ge RB$ the numerator has magnitude at least $|A|^2/2$; otherwise $B\ge\max(|A|,B)/R$. The upper bound follows from the coefficient sum. Consequently $|h(f^j(x))-2^j h(x)|\le(2^j-1)C_h$, and the canonical height obeys $|\widehat h(x)-h(x)|\le C_h$. Find $j$ with $\exp h(u_j)>2R^2$. This search terminates because the orbit is wandering and a bounded-height rational set is finite; it yields $\widehat h(\gamma)>2^{-j}\log 2>\lambda=2^{-j-1}$.

Write $L_1$ for the log mass of the primes outside $S$ with valuation exactly one in $u_n$. Since a prime of positive valuation at least two costs at least two copies of its log in the numerator and all the distinct primes cost $N$, we have
\[
 L_1\ge 2N-h(u_n)\ge 3h(u_{n-3})-2C-7C_h
       \ge 3\lambda\,2^{n-3}-2C-10C_h .
\]
An old prime outside $S$ dividing $u_n$ and some $u_i$ with $1\le i<n$ divides $u_i$ with $i\le\lfloor n/2\rfloor$ or else $v_{n-i}$ with $n-i\le\lfloor n/2\rfloor$, by reduction modulo that prime and the polynomial recurrence. Its whole log mass is therefore at most
\[
 \sum_{j=1}^{\lfloor n/2\rfloor}\big(h(u_j)+h(v_j)\big)
 \le (h(\gamma)+2 C_h)\,2^{1+\lfloor n/2\rfloor}.
\]
The lower bound dominates this upper bound effectively for every sufficiently large $n$. After division by $2^n$ the upper bound decreases to zero while the lower bound increases to a strictly positive constant. The same canonical-height lower bound explicitly makes $h(u_{n-3})$ exceed the exceptional rational-height bound. These computable conditions yield (1) at every $n>N$ for a single computable $N\ge1$. There is no need to identify the entire exceptional locus exactly or to know a symbolic canonical height.

## 2. A prime from (1) fills the corresponding ramification kernel

Let $K_n$ be the splitting field of $f^n$ and $G_n=\operatorname{Gal}(K_n/\mathbb Q)$. The roots through level $n$ form a full binary tree. The derivative product gives
\[
 \operatorname{disc}(f^k)=
     \pm\,2^{k2^k}\prod_{i=1}^{k}u_i^{\,2^{k-i}} .
\]
Indeed $(f^k)'(X)=2^k\prod_{j=0}^{k-1}(f^j(X)-\gamma)$; each root of $f^{k-j}$ occurs $2^j$ times when taking that product, giving the stated exponents. The prime of (1) is unramified in $K_{n-1}$ and $f^{n-1}$ has distinct roots modulo every place over $p$. Completing the square, the two children of a parent $\alpha$ come from $\sqrt{\alpha-f(\gamma)}$. Since $n\ge2$, multiplication over all parents gives $f^{n-1}(f(\gamma))=u_n$. Every radicand is integral above $p$; exactly one has valuation one and all others have valuation zero, at any fixed place above $p$ (the base extension is unramified).

At odd residue characteristic square roots of units are unramified and the root of a valuation-one radicand is ramified quadratic. Thus local inertia gives precisely one bottom-level swap. Conjugate it by arbitrary elements of $G_n$: stability gives transitivity on parents and supplies one swap for each parent. These generate the entire elementary abelian bottom-level kernel. This argument also follows from the known square-class criterion in the original [Jones paper, §3](https://arxiv.org/pdf/math/0612415v1). Induction gives
\[
 G_{N+t}=\operatorname{res}_{N+t,N}^{-1}(G_N)
       \subseteq \operatorname{Aut}(T_{N+t})
 \quad(t\ge0).
\]
In particular the infinite index in the full tree group is finite (the numerical index equals the finite index at depth $N$).

## 3. Fixed points, natural density, and a quantitative upper bound

Put $p_0=1$, and let $p_t$ be the probability that a uniformly random automorphism of a full binary tree of depth $t$ fixes a leaf. Conditioning on the first swap gives $p_{t+1}=p_t-p_t^2/2$. Therefore $p_t\le2/(t+2)$ and $p_t\sim2/t$: apply the reciprocal recurrence and note $p_t\downarrow0$. If an element of $G_N$ fixes $m$ leaves, its independent extensions over these leaves fix some level-$N+t$ leaf with probability $1-(1-p_t)^m$. The average of $m$ is one by transitivity and Burnside, hence the fixed-point proportion is at most $p_t$ and is $p_t+O_N(p_t^2)$.

For any fixed $n$, if an orbit term with index at least $n$ is zero modulo a prime, the residue of an earlier orbit integer is a root of $f^n$. The primes from earlier nonzero terms form a finite set. For primes away from $\operatorname{disc}(f^n)$, having a root is equivalent to Frobenius belonging to the union of the conjugacy classes with a fixed point at level $n$. Chebotarev gives upper natural density at most this fixed-point proportion, and $n\to\infty$ proves the original conjecture.

For the optional prime-count bound, put $d_n=[K_n:\mathbb Q]\le2^{2^n-1}$ and $\Delta_n=|\operatorname{disc}(K_n)|$. At every ramified rational prime the exponent in $\Delta_n$ is at most $d_n(1+v_p(d_n))$: apply the local different bound $e-1+e\,v_p(e)$ over the maximal unramified subfield, and use $e\mid d_n$. Thus the discriminant support formula and $h(u_i)=O_f(2^i)$ give
\[
 \log\Delta_n\le d_n\big(\log\operatorname{rad}(\operatorname{disc}(f^n))+\log d_n\big)
           =O_f(d_n n2^n).
\]
The absolute form of [Thorner–Zaman Theorem 1.1 and (1.9)](https://arxiv.org/pdf/1803.02823v3#page=2) gives an upper bound $O((|C|/|G_n|)\operatorname{Li}(x))$ for every unramified Frobenius class $C$, whenever $x\ge(\Delta_n d_n^{d_n})^{c}$ for an absolute $c$. The possible real exceptional zero costs at most an absolute factor in this upper bound. Choose
\[
 n=\left\lfloor\log_2\left(\frac{\log\log x}{100\log2}\right)\right\rfloor .
\]
Then $n\asymp\log\log\log x$, $d_n\le(\log x)^{1/100}$, and $\log(\Delta_n d_n^{d_n})=o(\log x)$, so the estimate applies simultaneously to all conjugacy classes. Sum over the classes with fixed points; their total normalized size is $O_f(1/n)$. The primes in the earlier nonzero terms and those dividing $\operatorname{disc}(f^n)$ number at most $O_{f,a_0}(n2^n)$ from the elementary heights and the displayed discriminant formula, negligible compared to $\pi(x)/n$. Odoni proved the same order of upper bound for Sylvester's particular sequence ([1985](https://doi.org/10.1112/jlms/s2-32.1.1); see [Faber–Granville §10](https://dms.umontreal.ca/~andrew/PDF/PrimeDynamics1.pdf#page=17)); this argument extends the bound to the exact Jones class, without claiming their conjectural much stronger power-scale count.

## 4. The eventual-stability extension suggested in the original article

The original paragraph after Conjecture 5.7 explicitly suggests the stronger density conclusion when $f$ is eventually stable and critically infinite. [Juul, Krieger, Looper, Manes, Thompson and Walton, Theorem 3](https://arxiv.org/pdf/1804.06053v2#page=2) already prove the finite-index result conditional on number-field $abc$ in the regular-tree case. The latter follows over each fixed number field from OpenAI's effective truncated Vojta theorem on $(\mathbb P^1,\{0,1,\infty\})$ for $K$-rational points, because $K_{\mathbb P^1}+\{0,1,\infty\}$ has degree one, $d(K)$ is fixed and one can absorb the finite exceptional points outside the divisor. Applying that finite-index result and the argument of §3 proves density zero for every eventual-stable non-PCF quadratic with an unramified marked backward tree.

The density conclusion also holds if the critical orbit hits the target once. More generally, over any number field $K$ and every $a_0\in K$, the primes of $\mathcal O_K$ dividing a nonzero term have density zero whenever the quadratic $f\in K[X]$ is critically infinite and the number of irreducible factors of $f^n$ over $K$ is eventually constant. To verify the potentially ramified case, choose $N$ after the unique possible exact critical hit and after factor counts stabilize. Let $g_i$ be the distinct irreducible factors of $f^N$, and let $\alpha_i$ be one root of each. Each $g_i(f^j(X))$ is squarefree: a repeated root would force $f^{N+m}(\gamma)=0$ for some $m\ge1$. The composed factors remain mutually coprime, so constant factor counts imply each $g_i(f^j(X))$ is irreducible. By the field-degree multiplication criterion (Capelli), $f^j(X)-\alpha_i$ is irreducible over $K(\alpha_i)$ for all $j\ge1$. Apply the previous regular-tree conclusion there after translating the target $\alpha_i$ to zero.

Outside finitely many bad reductions, a prime $\mathfrak p$ of $K$ dividing a nonzero orbit term of index $n\ge N$ gives a root $f^{n-N}(a_0)\bmod\mathfrak p$ of some $g_i$ over the residue field. Thus it has a relative-degree-one prime $\mathfrak P$ of $K(\alpha_i)$ for which $\alpha_i$ reduces to that root, by the factorization criterion for unramified monogenic reduction after excluding the finitely many discriminant and denominator primes. This produces a divisor of the nonzero term $f^{n-N}(a_0)-\alpha_i$ with the same absolute norm. The sum of the finitely many corresponding density-zero counting functions upstairs is $o(\operatorname{Li}(x))$ by the prime ideal theorem, and bounds the count downstairs apart from finitely many primes. This proves the suggested extension, but not the distinct conjecture asserting eventual stability itself.

## Related Work

* Jones's 2006 paper explicitly gives the prime-divisor route and several unconditional families; [Jones's archival survey, Conjectures 8 and 22](https://arxiv.org/pdf/2605.21666v1#page=17), was originally written in 2007 and uploaded unchanged in 2026; it corroborates the exact wording and makes the old implications explicit, but is not evidence that the author recently surveyed the current status. The new input is the published December 2026 OpenAI theorem, not a previously unknown way of getting density from prime divisors. The Boston–Jones conjecture for separable polynomials has different hypotheses.
* [Juul–Krieger–Looper–Manes–Thompson–Walton (2018 preprint; Springer 2019), Theorem 3](https://arxiv.org/pdf/1804.06053v2#page=2) gives the finite-index theorem for all non-PCF eventually stable quadratics with regular preimage trees conditional on number-field $abc$. Their Propositions 11–12 already use separation of old primes at the halfway point and controlled squarefree mass from a pullback divisor of degree at least eight. The explicit rational cutoff in §1 uses the effective constants in OpenAI's theorem; the earlier proof mechanism is theirs. The separate eventual-stability conjecture cannot simply be assumed for all rational functions after [Tucker–Zhu arXiv:2610.28688v1](https://arxiv.org/pdf/2610.28688v1), who give a degree-six power-map counterexample to the general conjecture, not to the quadratic hypotheses here.
* [Doyle–Hindes, published 30 November 2026](https://doi.org/10.1017/etds.2026.10349), Theorem 1.14 requires sufficiently large common degree (at least beyond 12 and a field-dependent threshold) and large coefficient heights; their Proposition 6.7 requires degree at least 12 as well. Their Theorem 6.3 gives a related sufficient Kummer criterion in lower degree but not maximal kernels, and hence not the asserted density, for every stable integral quadratic. [Hindes, arXiv:2508.05795v1](https://arxiv.org/pdf/2508.05795v1), Corollary 1.8, is also a large-prime-degree result.
* [Stoll, arXiv:2611.14014v1](https://arxiv.org/pdf/2611.14014v1), Question 1.1, asks for the full arboreal image at every level for certain centered $X^2+a$, a different strength and not the arbitrary translated stable case. [Fariña-Asategui–Radi, arXiv:2503.00185v2](https://arxiv.org/abs/2503.00185), Theorem 1.2, studies the group-theoretic fixed-point proportion of self-similar groups, not the arithmetic maximal-kernel hypothesis.
* [Goel, Hexagon Math 2612.01670v1](https://hexagonmath.org/2612.01670v1), Theorem 1.3, proves bounds for ordinary primitive divisors in a uniform setting, not valuation one and the arboreal theorem here. [Pineda Montoya, Hexagon Math 2612.02772v1](https://hexagonmath.org/2612.02772v1), §§2–6, obtains chosen marked target families and simultaneous tree independence by varying parameters; this does not assert such an image for a given arbitrary stable integral quadratic.
* MathNotSlop's existing [uniform squarefree primitive divisor note](https://mathnotslop.github.io/notes/uniform-squarefree-dynamical-primitive/) already covers the valuation-one ingredient via a stronger moving-divisor argument. The new exact archival question answered here is the density statement. [Sutherland's source-level verification page](https://math.mit.edu/~drew/vojta/) reports checks for the formal classical inputs at the specified OpenAI commit; it does not certify this new application or its exposition.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the proof and compared earlier work.

## AI Reviewers

OpenAI Dot independently checked the valuation bounds, inertia argument, counting estimate and prior scope.
