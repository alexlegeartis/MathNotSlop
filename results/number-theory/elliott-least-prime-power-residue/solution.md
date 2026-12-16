# The mean of the least prime k-th power residue (1968)

**Abstract.** For every fixed $k\ge2$, Elliott conjectured a finite limiting mean for the least prime $k$-th power residue at primes $p\equiv1\pmod k$. The December 2026 Dedekind ERH theorem and effective Chebotarev give the mean and every fixed positive moment, with a power-saving error. The limiting law includes the quadratic relations present when $k$ is even.

## Original question

Fix $k\ge2$. For a prime $p\equiv1\pmod k$, let $r_k(p)$ be the least prime $q\ne p$ whose image in $\mathbb F_p^\times$ is a $k$-th power. Put $r_k(p)=0$ at all other primes. Elliott asked for an asymptotic over all primes with this zero convention.

> It is natural to conjecture that the asymptotic equality
>
> $$
> \sum_{p\le x}r_k(p)\sim e_k x(\log x)^{-1},\qquad\text{as }x\to\infty,
> $$
>
> holds.

[P. D. T. A. Elliott, *Some notes on $k$-th power residues* (1968), p. 155](https://matwbn.icm.edu.pl/ksiazki/aa/aa14/aa14112.pdf#page=4). Elliott later proved the mean for $k=2,3,4$ and smaller moments for arbitrary $k$ ([1971, Theorem 1](https://doi.org/10.1112/jlms/s2-3.2.205)).

## Theorem

Let $q_j$ be the $j$-th prime, set $q_0=0$, and define $\rho_k=1-1/k$ and $\gamma_k=-\log\rho_k$. For squarefree $d>1$ let $\Delta(d)$ be the discriminant of $\mathbb Q(\sqrt d)$, and put $\Delta(1)=1$. For odd $k$ put $\mathcal D_{k,j}=\{1\}$. For even $k$ let $\mathcal D_{k,j}$ be the set of squarefree $d$ with prime factors among $q_1,\ldots,q_j$ and $\Delta(d)\mid k$.

The density of $r_k(p)>q_j$ among all primes is
$$
t_{k,j}=\frac{\rho_k^j}{\varphi(k)}
\sum_{d\in\mathcal D_{k,j}}\left(-\frac1{k-1}\right)^{\omega(d)},
\tag{1}
$$
where $\omega(d)$ counts distinct prime factors. This formula does not require ERH.

For every fixed $k\ge2$, real $\alpha>0$, and $0<\delta<\gamma_k/[2(\log 2+\gamma_k)]$,
$$
\sum_{\substack{p\le x\\p\ \mathrm{prime}}}r_k(p)^\alpha
=C_{k,\alpha}\operatorname{Li}(x)+O_{k,\alpha,\delta}(x^{1-\delta}),
\qquad
C_{k,\alpha}=\sum_{j\ge1}q_j^\alpha(t_{k,j-1}-t_{k,j})>0,
\tag{2}
$$
where $\operatorname{Li}(x)=\int_2^x dt/\log t$. The constant series converges with a geometric tail up to a polynomial factor. In particular, $e_k=C_{k,1}$. Over eligible primes only, multiply the limiting moment by $\varphi(k)$. Allowing $q=p$ as a zero residue changes only finitely many terms, by the pointwise bound below.

## The exact splitting law

For a finite set of rational primes $S$, write $K=\mathbb Q(\zeta_k)$ and $F_S=K(q^{1/k}:q\in S)$, taking the positive real roots. This is Galois over $\mathbb Q$. Outside the primes dividing $k\prod_{q\in S}q$, the defining polynomials have separable reductions. Their roots lift over unramified local extensions, so $F_S$ is unramified outside this set. At a prime outside it, splitting completely in $F_S$ means $p\equiv1\pmod k$ and that every $q\in S$ is a $k$-th power: with $\mu_k$ present, one root of $X^k-q$ in the residue field gives all of them.

**Lemma.** Let $\mathcal D_k(S)$ have the definition of $\mathcal D_{k,j}$ with $S$ in place of the first $j$ primes. Then
$$
[F_S:\mathbb Q]=\frac{\varphi(k)k^{|S|}}{|\mathcal D_k(S)|}.
\tag{3}
$$

**Proof.** The action on the chosen roots identifies $\operatorname{Gal}(F_S/K)$ with a subgroup of $(\mathbb Z/k\mathbb Z)^S$. Its annihilator under the usual character pairing consists of the exponent vectors $0\le a_q<k$ such that $z=\prod_{q\in S}q^{a_q/k}\in K$. If so, $\mathbb Q(z)$ is a real normal extension because $K/\mathbb Q$ is abelian. All conjugates of $z$ are therefore real roots of $X^k-z^k$. For odd $k$ there is only one real root, and $z$ is rational, so every $a_q=0$. For even $k$ the only possible nontrivial conjugate is $-z$; thus $z^2\in\mathbb Q$, forcing every $a_q$ to be $0$ or $k/2$ by unique factorization. The resulting $\sqrt d$ lies in $K$ exactly when $\Delta(d)\mid k$, by the conductor formula for the primitive quadratic character of $\mathbb Q(\sqrt d)$. The annihilator has size $|\mathcal D_k(S)|$. Its size times the order of the subgroup is $k^{|S|}$, proving (3).

For $Q_j=\{q_1,\ldots,q_j\}$, inclusion–exclusion and ordinary Chebotarev give the density of $r_k(p)>q_j$ as $\sum_{S\subseteq Q_j}(-1)^{|S|}/[F_S:\mathbb Q]$. Insert (3) and group the finite sum by $d\in\mathcal D_{k,j}$. The subsets containing the prime support of $d$ contribute $\varphi(k)^{-1}(-1/k)^{\omega(d)}\rho_k^{j-\omega(d)}$, giving (1). Every $d$ that occurs is supported on primes dividing $k$, so $0\le t_{k,j}\ll_k\rho_k^j$; the densities decrease by nesting.

For odd $k$, the mass at $q_j$ is $\rho_k^{j-1}/(k\varphi(k))$. For even $k$, primes dividing $k$ cannot in general be treated independently. In [Pappalardi's example (1997), p. 862](https://doi.org/10.1090/S0025-5718-97-00805-3), $k=42$ and $S=\{3,7\}$. Neither $3$ nor $7$ is a square in $\mathbb Q(\zeta_{42})$, but $\sqrt{21}$ is in that field since $\Delta(21)=21$. Joint splitting conditional on $p\equiv1\pmod{42}$ has density $2/42^2$, not $1/42^2$.

## Uniform estimates

For a Galois extension $F/\mathbb Q$, put $n_F=[F:\mathbb Q]$ and $\operatorname{rd}(F)=|\operatorname{disc}F|^{1/n_F}$. Let $\pi_F(x)$ count unramified rational primes at most $x$ which split completely in $F$. The identity conjugacy class in [Grenié–Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf#page=3) gives
$$
\pi_F(x)=\frac{\operatorname{Li}(x)}{n_F}
+O\!\left(\sqrt x\,(\log\operatorname{rd}(F)+\log(2x))\right).
\tag{4}
$$
Here the implied constant is universal: divide the displayed Grenié–Molteni inequality by $n_F$. The required Riemann hypothesis is for Dedekind zeta functions. It follows from [OpenAI’s December 2026 theorem, pinned Lean statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L223-L246), independently replayed by [Andrew Sutherland](https://math.mit.edu/~drew/erh/index.html). No claim on the holomorphy of general Artin $L$-functions is needed here.

At a ramified prime $\ell$, let $e_\ell$ be its ramification index in $F$. Pass to the maximal unramified subextension of a completion. Its remaining totally ramified extension has an integral power basis generated by a uniformizer $\varpi$, with an Eisenstein polynomial $P$ of degree $e_\ell$. The different is generated by $P'(\varpi)$. Its nonzero summands have distinct valuations modulo $e_\ell$, so the leading summand $e_\ell\varpi^{e_\ell-1}$ bounds the different exponent above by $e_\ell-1+e_\ell v_\ell(e_\ell)$. Taking norms and dividing by $n_F$ bounds the normalized discriminant exponent by $1+v_\ell(e_\ell)$. Since $e_\ell\mid n_F$, summing over $\ell$ gives
$$
\log\operatorname{rd}(F)\le\sum_{\ell\ {\rm ramified}}\log\ell+\log n_F.
$$
In particular, for $S\subseteq Q_J$ this is $O_k(1+J\log(2J))$, using the support of ramification, $[F_S:\mathbb Q]\le\varphi(k)k^J$, and $q_J\ll J\log(2J)$ ([Rosser–Schoenfeld, (3.13)](https://doi.org/10.1215/ijm/1255631807)).

For an eligible prime $p$, the subgroup of $k$-th powers in $(\mathbb Z/p\mathbb Z)^\times$ fixes a cyclic degree-$k$ subfield $E_p$ of $\mathbb Q(\zeta_p)$. Its completely split unramified primes are precisely those qualifying for $r_k(p)$. The sole ramified prime $p$ is totally and tamely ramified with index $k$, so $|\operatorname{disc}E_p|=p^{k-1}$. Apply (4) at $x=(1+\log p)^4$; the main term dominates the error for large $p$. After absorbing the finite small primes,
$$
r_k(p)\ll_k(1+\log p)^4.
\tag{5}
$$

## Proof of the moment asymptotic

Put $D_j(x)=\#\{p\le x:r_k(p)>q_j\}$. Uniformly for $0\le j\le J$, include and exclude the complete splitting conditions after omitting the primes dividing $k\prod_{i\le j}q_i$. This costs at most $j+\omega(k)$ in the original count and in each splitting count. By (4) and the root discriminant estimate,
$$
D_j(x)=t_{k,j}\operatorname{Li}(x)
+O_k\!\left(2^j\sqrt x\,(\log(2x)+J\log(2J))\right).
\tag{6}
$$
For $j=0$ the only splitting field is $K$, so this counts the eligible primes.

For $j\le J$ use $D_{j-1}(x)-D_j(x)$ to count the terms with $r_k(p)=q_j$. By (5), the actual tail $r_k(p)>q_J$ is bounded by $O_{k,\alpha}((1+\log x)^{4\alpha}D_J(x))$. The limiting mass sums to $t_{k,0}=1/\varphi(k)>0$, so $C_{k,\alpha}>0$; its tail above $J$ is $O_{k,\alpha}((1+J)^{2\alpha}\rho_k^J)$ by geometric decay and $q_j\ll j^2$. These estimates give an effective bound for the tail when evaluating $C_{k,\alpha}$ for an effectively supplied $\alpha$.

Choose $J=\lfloor\log x/[2(\log 2+\gamma_k)]\rfloor$. In (6), in the completion of the main term and in the actual tail, the errors are bounded by powers of $\log(2x)$ times $2^J\sqrt x+x\rho_k^J$. Both terms are $O_k(x^{1-\gamma_k/(2(\log 2+\gamma_k))})$. The strict inequality on $\delta$ absorbs all the logarithms and proves (2).

## Related Work

Elliott established the finite Kummer splitting reduction in [1967, Lemmas 5 and 8](https://doi.org/10.4064/aa-13-2-131-149), with [a 1968 corrigendum](https://doi.org/10.4064/aa-14-4-437) concerning the prime $2$. He used inclusion–exclusion for the residue statistic in [1968, pp. 155–157](https://matwbn.icm.edu.pl/ksiazki/aa/aa14/aa14112.pdf#page=4). [Pappalardi (1997), Theorem 4.1 and the following remark](https://doi.org/10.1090/S0025-5718-97-00805-3) gives the correction for squarefree Kummer exponents, including $k=42$. The general exact Kummer degrees also follow within [Perucca–Sgobba–Tronto (2020), Sections 3–7](https://doi.org/10.1142/S1793042120501146). Here (1) makes the effect on the least-residue law explicit.

[Elliott (1971), Theorem 1](https://doi.org/10.1112/jlms/s2-3.2.205) gives the unconditional asymptotic for $0<\alpha<4/(k-1)$, in particular $\alpha=1$ for $k=2,3,4$. [Benli–Pollack (2019), Theorems 1–3](https://www.pollack-math.net/residuenotes5.pdf) prove the abundance of small prime power residues for these three exponents, not the all-$k$ mean. [Pollack (2013), Theorems 1.2–1.3](https://www.pollack-math.net/cyclic.pdf) averages the least completely split prime over all cyclic fields of fixed odd prime degree, including composite conductors. The October 2026 [*Unconditional implications of the Quasi-Riemann Hypothesis*, Hexagon 2610.00178v1, Section 26, Theorem 26.1](https://hexagonmath.org/pdf/2610.00178v1#page=83), credited in the PDF to GPT 6 Astra and [listed publicly under Shubhrajit Bhattacharya](https://hub.valency.io/works/W_3drjq8uk?view=contributions), transfers Pollack’s theorem using a fixed zero-free strip. That different averaging family gives different local factors and a different constant. The new estimate here uses a growing list of test primes and root-discriminant-normalized Chebotarev; a fixed set of test primes would not justify unrestricted moments.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument, checked the cited scope, and drafted the note. The moment theorem is not formalized in Lean here; the cited Dedekind ERH input is formally proved in the pinned source.

## AI Reviewers

A separate OpenAI Dot review (GPT-6.3 Astra, Max reasoning) checked the original scope and the distribution, discriminant and error estimates.

