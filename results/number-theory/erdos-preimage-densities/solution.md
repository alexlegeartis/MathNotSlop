# Positive Densities for Erdős’s Preimage Sets

## Abstract

Let \(d_0(n)\) be the product of the positive exponents in the prime factorization of \(n\), with \(d_0(1)=1\). Erdős asked how often an integer has exactly \(k\) preimages under \(n\mapsto n+d_0(n)\). We show that these sets have positive natural density \(\beta_k\) for every \(k\ge0\), with \(\beta_0\ge1/16\). We first approximate the preimage count by periodic functions, then use congruences to prescribe the number of hits in the limit.

## 1. Statement

For \(n=\prod_p p^{e_p}\), put \(d_0(n)=\prod_{e_p>0}e_p\), with \(d_0(1)=1\). For each positive integer \(m\), let
\[
  r(m)=\#\{n\ge1:n+d_0(n)=m\}.
\]
Erdős asked whether the sets of integers with a given preimage count have densities, and whether those densities are positive [1, p. 80].

**Theorem.** For every integer \(k\ge0\) the limit
\[
  \beta_k=\lim_{X\to\infty}\frac{1}{X}\#\{1\le m\le X:r(m)=k\}
\]
exists and is strictly positive. Moreover,
\[
  \sum_{k\ge0}\beta_k=1,\qquad
  \sum_{k\ge0}k\beta_k=1,\qquad \beta_0\ge\frac1{16}.
\]

## 2. Proof

### 2.1. From periodic models to natural density

An integer is powerful if every prime dividing it occurs to at least the second power; we include \(1\). For each prime exponent \(e>0\), there are \(e\) allowable powerful-divisor exponents, namely \(0,2,\ldots,e\). Thus \(d_0(n)\) counts the powerful divisors of \(n\). Let \(F_D(n)\) count only those at most \(D\). It is periodic, lies in \([1,D]\), and
\[
  \#\{n\le X:d_0(n)\ne F_D(n)\}\le XT_D,
  \qquad T_D=\sum_{\substack{d>D\\d\ \mathrm{powerful}}}d^{-1}\longrightarrow0.
\]
Convergence follows by writing powerful \(d\) as \(a^2b^3\) with squarefree \(b\).

Let \(Y\) be Haar-uniform in \(\widehat{\mathbb Z}\), so its prime-adic coordinates are independent. For each fixed \(j\), \(\prod_p\max(1,v_p(Y-j))\) is finite almost surely: the probabilities of \(p^2\mid Y-j\) are summable, and \(v_p(Y-j)<\infty\) almost surely for each \(p\). We write \(F(Y-j)\) for this product. Write
\[
 R(Y)=\sum_{j\ge1}\mathbf 1_{\{F(Y-j)=j\}},\qquad
 R_D(Y)=\sum_{1\le j\le D}\mathbf 1_{\{F_D(Y-j)=j\}}.
\]
Shift invariance and Tonelli give \(\mathbb E R=1\). They also give
\[
 \mathbb E|R-R_D|
 \le\sum_{j\ge1}\mathbb E\big|\mathbf1_{\{F(Y)=j\}}-
             \mathbf1_{\{F_D(Y)=j\}}\big|
 =2\Pr(F(Y)\ne F_D(Y))\le2T_D .
\]
For positive integer targets \(y\le X\), replacing \(d_0\) by \(F_D\) changes the multiplicity at no more than \(2XT_D\) targets, since each changed source \(n\le X\) affects at most two targets. With \(F_D\), the multiplicity is periodic once \(y>D\) and its distribution is that of \(R_D(Y)\). It follows by letting \(D\to\infty\) that the natural densities exist and \(\beta_k=\Pr(R=k)\). The assertions about total mass and mean now follow from \(\mathbb E R=1\).

### 2.2. Positive density for \(k\ge1\)

Fix \(k\ge1\). Choose \(k-1\) distinct prime offsets \(h_\ell>1\), none if \(k=1\). Take an integer \(H>\max(\{1\}\cup\{h_\ell\})\), an integer \(P>8H\), and distinct auxiliary primes \(r_\ell>P\). Impose the following finite collection \(C\) of congruences:
\[
 Y\equiv0\pmod{p^{e(p)}}\quad(p\le P,\ p^{e(p)}>H),\qquad
 Y\equiv h_\ell+r_\ell^{h_\ell}\pmod{r_\ell^{h_\ell+1}}.
\]
Choose one exponent \(e(p)\) for each small prime. All the moduli are coprime, so \(C\) has positive probability.

For \(1\le j\le H\), the primes up to \(P\) contribute exactly \(d_0(j)\). The auxiliary primes contribute an extra factor \(h_\ell\) precisely at \(j=h_\ell\). The chance, conditional on \(C\), that any of these \(H\) offsets picks up a square factor from any other prime is at most \(H\sum_{m>P}m^{-2}\le H/P\). If none does, the hits among the first \(H\) offsets are exactly \(1\) and the \(h_\ell\). Indeed, \(d_0(j)<j\) for \(j>1\) and \(d_0(h_\ell)=1\).

To control the other offsets without paying for the small probability of \(C\), we bound moments *conditional* on \(C\). If \(j>H\) and \(p\le P\), then \(v_p(Y-j)=v_p(j)\) when \(v_p(j)<e(p)\). Otherwise it has the distribution \(e(p)+G\), where \(\Pr(G\ge t)=p^{-t}\) for \(t\ge0\). The conditional second moment of \(\max(1,v_p(Y-j))\) is therefore at most
\[
 \max(1,v_p(j))^2(1+A/p)
\]
for an absolute \(A\), with the factor \(1+A/p\) only needed if \(p\mid j\). This follows from \(\mathbb E G=O(1/p)\), \(\mathbb E G^2=O(1/p)\) and \(e(p)\ge1\). At each auxiliary prime \(r_\ell\), put \(t=v_{r_\ell}(j-h_\ell)\). If \(t<h_\ell\), the valuation is \(t\); if \(t>h_\ell\), it is \(h_\ell\); if \(t=h_\ell\), it is either \(h_\ell\) or has distribution \(h_\ell+1+G\). Its second moment is bounded in terms of \(h_\ell\) alone, uniformly in the chosen primes. Finally, at unconditioned primes the second moments are \(1+O(p^{-2})\), giving a bounded product.

Conditional independence now gives
\[
 \mathbb E[F(Y-j)^2\mid C]
 \ll_k d_0(j)^2\prod_{p\mid j}(1+A/p)
 \ll_k j^{1/2}.
\]
For the last inequality each factor is \(j^{o(1)}\): for large \(p\) and all \(e\ge1\), \(e^2\le p^{\eta e}\) and \(1+A/p\le p^\eta\) for any chosen \(\eta>0\). The finitely many remaining primes cost only a constant since exponential growth in \(e\) dominates \(e^2\). All constants are independent of \(H\), \(P\), the auxiliary primes, and the congruence exponents. Thus
\[
 \Pr(\exists j>H:\ F(Y-j)=j\mid C)\ll_k \sum_{j>H}j^{-3/2}.
\]
Choose \(H\) so large that this bound is less than \(1/2\), and then choose \(P>8H\). Both types of unwanted hit have combined conditional probability less than one. Hence \(\Pr(R=k)>0\).

### 2.3. Positive density of missing values

If \(m\equiv4\pmod8\) and no odd prime square divides \(m(m+1)\), then \(d_0(m)=2\) and \(d_0(m+1)=1\), giving two preimages of \(m+2\). This event has density \(\frac18\prod_{p>2}(1-2p^{-2})\): finite sets of conditions have the finite CRT product, and the tail error vanishes by a union bound over odd squares up to \(X+1\). Since \(\sum_{p>2} p^{-2}\le\sum_{j\ge1}(2j+1)^{-2}\le\sum_{j\ge1}\frac{1}{4j(j+1)}=\frac14\), the product is at least \(1/2\). Therefore \(\Pr(R\ge2)\ge1/16\). The identity \(\mathbb E R=1\) gives \(\Pr(R=0)\ge\Pr(R\ge2)\).

## AI Usage

OpenAI Dot developed the argument and drafted the note as part of OpenSmallProblems.

## References

1. P. Erdős, [Some unconventional problems in number theory](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=10), *Acta Math. Acad. Sci. Hungar.* **33** (1979), 71–80, p. 80.
