# Critical extinction in preferential Y-linked bisexual branching (2009)

Alexey Kravatskiy

Research led by OpenAI Dot.

Research led by OpenAI Dot

## Original conjecture

González, Gutiérrez, Martínez and Mota, *On Y-linked genes and bisexual branching processes*, Pliska Studia Mathematica Bulgarica 19 (2009), 111–120, [p. 118 following Theorem 5](https://www.math.bas.bg/pliska/Pliska-19/Pliska-19-2009-111-120.pdf#page=9), conjectured that if $\alpha<1/2$ and $\alpha m_r=(1-\alpha)m_R>1$, then the probability that both type-specific mating-unit counts tend to infinity is zero. Here $\alpha$ is the common female-offspring probability, and $m_R,m_r$ are the mean total offspring counts of the preferred and nonpreferred types. The model requires offspring laws of finite variance, independent reproduction vectors, conditional binomial sex assignments, perfect-fidelity mating, and absolute preference for type $R$ males. The strict cases on either side of the growth threshold are proved in their Theorem 5. The balanced-sex case $\alpha=1/2$ is separately posed and not claimed.

An earlier formulation is [González–Hull–Martínez–Mota (2006), Conjecture 1, p. 239](https://doi.org/10.1016/j.mbs.2006.03.010): under $\alpha m_R\le1<\alpha m_r\le(1-\alpha)m_R$, the probability of preferred-type indefinite growth is zero. The same critical equality was the remaining residual after the strict-case results; we treat the two formulations as one linked historical family.

## 2. Formulation and result

Use $R_n=ZR_n$, $r_n=Zr_n$ for the respective couple counts. Given generation $n$, each R couple generates an independent copy of the female/male vector $(f^R,m^R)$; each r couple generates a copy of $(f^r,m^r)$. In each case the total offspring is a nonnegative integer random variable, with mean $m_R$ or $m_r$, finite variance, and is divided binomially into females (probability $\alpha$) and males (probability $1-\alpha$). All vectors are independent across couples, types and generations, as stipulated on p. 113, and the two laws can differ. The lowercase $m^R,m^r$ here denote random male counts, not the numerical total means $m_R,m_r$. Write $F^R_{n+1}, M^R_{n+1}$ and $F^r_{n+1}, M^r_{n+1}$ for the corresponding generation totals, and $F_{n+1}=F^R_{n+1}+F^r_{n+1}$.

The source's preferential perfect-fidelity pairing is exactly


$$
R_{n+1}=\min\{F_{n+1},M^R_{n+1}\},\qquad
 r_{n+1}=\min\{(F_{n+1}-M^R_{n+1})_+,M^r_{n+1}\},
$$


where $x_+=\max(x,0)$, and $R_0=i,\ r_0=j$ are fixed positive integers. If either coordinate is zero it remains zero thereafter because there is no transmission of the other type. Define $\mathcal F_n$ to contain the initial counts and the reproduction vectors for generations before $n$, so that the generation-$n$ reproduction vectors are independent of $\mathcal F_n$, and $R_n,r_n$ are measurable in $\mathcal F_n$.

**Theorem.** Under the source assumptions, if $0<\alpha<1/2$ and $1<(1-\alpha)m_R=\alpha m_r$, then almost surely at least one type becomes extinct in finite time. In particular $\mathbb P_{(i,j)}(A_{\infty,\infty})=0$, as conjectured. The argument in fact applies when $1<(1-\alpha)m_R$ and $\alpha m_r\le(1-\alpha)m_R$, which includes previously known strict/subcritical cases, not claimed new.

The mechanism is that on any path retaining a recessive-type couple every preferred-type male necessarily mates. Thus preferred-type couples reproduce exactly as a male-only supercritical Galton–Watson process. Since female production among preferred couples is lower than male production, every such couple places a fixed average drain on the females left for r-type couples. At the equality of growth factors this drain accumulates without bound after division by the shared geometric factor, while all centered reproduction errors are absolutely summable on that scale. Nonnegativity of the r-count forbids such coexistence.

## 3. Complete proof

Let $\lambda=(1-\alpha)m_R>1$, $\nu=\alpha m_r\le\lambda$, $a=\alpha m_R$, and $\delta=(1-2\alpha)m_R>0$. For all generations, define the centered real error


$$
D_{n+1}=F^R_{n+1}-M^R_{n+1}+F^r_{n+1}-(\nu r_n-\delta R_n).
$$


Since $\mathbb E(f^R-m^R)=(2\alpha-1)m_R=-\delta$ and $\mathbb E f^r=\nu$, conditional expectation given $\mathcal F_n$ yields zero. The variance of $f^R-m^R$ is finite because its absolute value is bounded by the total offspring; similarly $f^r$ has finite variance. Conditional on known counts, sums of independent reproduction vectors have


$$
\mathbb E(D_{n+1}^2\mid \mathcal F_n)
 =R_n\,\mathrm{Var}(f^R-m^R)+r_n\,\mathrm{Var}(f^r)
 \le C(R_n+r_n)
$$


for a finite deterministic constant $C$. No independence of the female and male components within the same vector is assumed.

**Absolute summability of noise.** Because $R_{n+1}\le M^R_{n+1}$, conditional expectation and induction give $\mathbb E R_n\le i\lambda^n$. Also $r_{n+1}\le F_{n+1}$, hence


$$
\mathbb E r_{n+1}\le a\,\mathbb E R_n+\nu\,\mathbb E r_n\le ai\lambda^n+\lambda\mathbb E r_n.
$$


Division by $\lambda^{n+1}$ and iteration give


$$
\mathbb E r_n\le\lambda^n\left(j+\frac{ai}{\lambda}n\right).
$$


Thus Cauchy–Schwarz and the variance estimate imply


$$
\sum_{n=0}^\infty \mathbb E\left[\frac{|D_{n+1}|}{\lambda^{n+1}}\right]
 \le C'\sum_{n=0}^\infty (n+1)^{1/2}\lambda^{-n/2-1}<\infty.
$$


The constant may depend on the fixed initial counts and reproduction laws. Tonelli's theorem proves


$$
\sum_{n=0}^\infty\frac{|D_{n+1}|}{\lambda^{n+1}}<\infty\qquad\text{almost surely}.
$$


In particular this pathwise noise statement holds without any conditioning on the coexistence event.

**Preferred-type branching comparison.** On the same probability space, pre-sample all the reproduction vectors as in the source. Set $\widetilde R_0=i$ and, using exactly the R-type male component of the generation-$n$ vector at each index,


$$
\widetilde R_{n+1}=\sum_{\ell=1}^{\widetilde R_n}m^R_{n,\ell}.
$$


This is an ordinary Galton–Watson chain with offspring mean $\lambda>1$ and finite second moment. By the classical finite-variance branching martingale theorem,


$$
\widetilde R_n/\lambda^n\to W,\qquad
 W>0 \text{ almost surely on nonextinction}.
$$


For completeness, this fact requires no more than the usual martingale convergence theorem. Starting with one individual, the martingale has expectation one, and its conditional variance increments satisfy
$\mathbb E[(\widetilde R_{n+1}/\lambda^{n+1}-\widetilde R_n/\lambda^n)^2]
=\sigma^2\lambda^{-n-2}$, where $\sigma^2=\mathrm{Var}(m^R)$. Hence it converges almost surely and in $L^2$, with nonnegative limit $W_1$ of expectation one. The branching decomposition of the law gives $W_1\stackrel d=\lambda^{-1}\sum_{h=1}^N W^{(h)}_1$, where $N$ has the male offspring law and the $W^{(h)}_1$ are independent copies, independent of $N$. Therefore $z=\mathbb P(W_1=0)<1$ solves $z=g(z)$ for the offspring pgf $g(s)=\mathbb E s^N$. Because the mean is $>1$, $g$ is strictly convex on $(0,1)$ (some $N\ge2$ has positive probability), and $g(0)>0$ by independent sex assignment and finite integer total offspring: the chance of no male is $\mathbb E\alpha^{N_{\rm total}}>0$. There is precisely one fixed point $q$ below 1; existence follows from $g(0)>0$ and $g'(1)=\lambda>1$, and strict convexity gives uniqueness. The probability of extinction is this $q$, by iteration $g^{\circ n}(0)\uparrow q$. Extinction implies $W_1=0$, and equality of probabilities shows the converse almost surely. Starting from $i$ individuals amounts to summing $i$ independent ordinary branching limits, or using the usual branching-property equality in law; the corresponding extinction and zero-limit probabilities are both $q^i$. This proves the claimed fact for $\widetilde R$.

Let $E=\{R_n\ge1,\ r_n\ge1\text{ for all }n\ge0\}$. For every generation on $E$, $r_{n+1}>0$ forces $F_{n+1}>M^R_{n+1}$. Hence $R_{n+1}=M^R_{n+1}$, and induction over $n$ with the same reproduction arrays proves $R_n=\widetilde R_n$ for every $n$ on $E$. In particular $\widetilde R$ does not become extinct there. The use of a male-only supercritical ordinary process on coexistence is a prior ingredient from González–Hull–Martínez–Mota (2006), p. 242, proof of Theorem 3.2 immediately before and after equation (4), also present in González–Martínez–Mota (2008) and explicitly credited in the proof of the balanced-sex theorem in González–Gutiérrez–Martínez–del Puerto (2015), pp. 25–26. The new use is the accumulation of the female deficit at the equal-growth boundary.

**Telescoping contradiction.** On $E$, since $F_{n+1}>M^R_{n+1}$, we have


$$
0\le r_{n+1}\le F_{n+1}-M^R_{n+1}
=\nu r_n-\delta R_n+D_{n+1}\le\lambda r_n-\delta R_n+D_{n+1}.
$$


Consequently for any integer $N\ge 1$,


$$
0\le \frac{r_N}{\lambda^N}
 \le j-\frac{\delta}{\lambda}\sum_{n=0}^{N-1}\frac{R_n}{\lambda^n}
 +\sum_{n=0}^{N-1}\frac{D_{n+1}}{\lambda^{n+1}}.
$$


On $E$ outside the union of the two null sets already proved, $R_n/\lambda^n=\widetilde R_n/\lambda^n\to W>0$. The first sum therefore tends to $+\infty$ whereas the signed noise sum converges absolutely to a finite number. As $\delta>0$, the displayed nonnegative upper bound tends to $-\infty$, a contradiction. Thus $\mathbb P(E)=0$. Since either zero coordinate remains zero, the complement of $E$ means a type becomes extinct in finite time. In particular $A_{\infty,\infty}\subseteq E$, yielding exactly the 2009 conjecture.

## 4. The 2006 extinction conjecture

Suppose also $\alpha m_R\le1<\alpha m_r\le (1-\alpha)m_R$, precisely the earlier Conjecture 1. These inequalities imply $\alpha<1/2$. The above result holds. If $R_n\to\infty$, R can never have reached zero, so by the result r must hit zero at finite time. Let $\tau=\inf\{n\ge0:r_n=0\}$. Given $\{\tau=t\}$ and history through time $t$, the future reproduction vectors retain their independent original laws, and without r-type couples,


$$
R_{n+1}=\min(F^R_{n+1},M^R_{n+1})\le F^R_{n+1}.
$$


Couple $R$ to an ordinary female-only Galton–Watson chain with the same future arrays, starting at $R_t$; inductively $R$ is bounded by it because female child counts are nonnegative. This chain has mean $\alpha m_R\le1$ and its offspring law has positive mass at zero, $\mathbb E(1-\alpha)^{N_{\rm total}}>0$, so extinction is certain. This classical fact follows, for example, from the pgf convexity and extinction fixed-point characterization, including the critical non-deterministic case. Since $R_t$ is a finite integer a.s., countably many possible $t,R_t$ suffice to conclude $\mathbb P(R_n\to\infty,\tau<\infty)=0$. Together with $\mathbb P(E)=0$, this proves the 2006 assertion under the finite second moment hypotheses considered here, including its previously missing equality residual. The stricter $\alpha m_r< (1-\alpha)m_R$ case and the single-type necessary condition were known, not new.

## Relation to earlier work

The male-only ordinary Galton–Watson comparison on coexistence is already present in [González–Hull–Martínez–Mota (2006)](https://doi.org/10.1016/j.mbs.2006.03.010), p. 242, proof of Theorem 3.2 before and after equation (4), also used in [González–Martínez–Mota (2008)](https://doi.org/10.1016/j.mbs.2008.07.009) and explicitly recalled in [González–Gutiérrez–Martínez–del Puerto (2015), p. 25](https://www.math.bas.bg/pliska/Pliska-24/Pliska-24-2015-021-034.pdf#page=6). The 2009 source explicitly leaves the equality case open after the strict-case results. The 2015 theorem treats $\alpha=1/2$ and $1<\alpha m_R<\alpha m_r$, a different parameter regime. The general framework of [Fritsch–Villemonais–Zalduendo (2024), arXiv:2206.09622](https://arxiv.org/abs/2206.09622) requires a componentwise superadditive mating map, which does not hold here: inputs $(F,M^R,M^r)=(0,1,0)$, $(1,0,1)$ produce separate r-counts 0 and 1 while the pooled input $(1,1,1)$ produces r-count zero. The new ingredient is the summability of the normalized reproduction errors and the telescoping female deficit in the critical equal-growth regime.

The 2009 and 2015 published Pliska PDFs were directly inspected; the 2006 published full text was recovered in indexed form. The 2008 published abstract and excerpts and 2009 authors' survey were available, not the full 2008 publisher PDF. The 2010 survey chapter by Molina and the exact 2005 and 2008 departmental preprint texts were not recovered. See the [official departmental preprint list](https://matematicas.unex.es/prepublicaciones/), items 98 and 126. No absolute priority assertion is made. We do not claim the balanced-sex case or an extension beyond the original 2009 finite-variance assumptions.

## AI Usage

OpenAI Dot identified the conjecture, derived the normalized-deficit argument and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the original formulation, the mathematical proof and the scoped priority evidence, including the 2006 male-only comparison.
