# Silverman’s gcd inequality beyond \(S\)-units (2004) and its sharp radical exponent

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Exact historical question and result

For a fixed finite set of rational primes \(S\), let \(|m|_S'\) be the prime-to-\(S\) part of a nonzero integer and \(\operatorname{rad}'_S(m)\) the product of its distinct prime divisors outside \(S\). [Silverman’s 2004 preprint, Example 1, (3) and the following paragraph](https://arxiv.org/pdf/math/0407415#page=4) asks for an unconditional proof over \(\mathbb Q\) that
\[
\gcd(a-1,b-1)\le \max(|a|,|b|)^\epsilon |ab|_S'^{\,1/(1+\delta\epsilon)}
\]
off a proper algebraic subset, with \(\epsilon>0\) and sharpened range \(0<\delta<1\). His paper appeared in 2005, Monatsh. Math. 145, 333–350. The exceptional set is allowed to depend on the fixed \(S\), not uniform over different finite sets of primes.

**Theorem.** Let \(n\ge2\), \(S\) be fixed, and \(\epsilon,\rho>0\) with \(\epsilon+(n-1)\rho>1\). Outside a proper hypersurface, every primitive \(\mathbf x=(x_0,\ldots,x_n)\in\mathbb Z^{n+1}\) satisfies
\[
\gcd(x_1-x_0,\ldots,x_n-x_0)
   \le H^\epsilon\operatorname{rad}'_S(x_0\cdots x_n)^\rho,\quad
 H=\max_i |x_i|.
\]
For rational \(\epsilon,\rho\) a nonzero homogeneous integer polynomial defining a suitable exceptional hypersurface is computable. At \(0<\epsilon<1\) the threshold \(\rho>(1-\epsilon)/(n-1)\) is sharp: at or below the threshold, for any proper algebraic exceptional set and any constant \(C_0>0\), there are primitive counterexamples even with the right side multiplied by \(C_0\).

For Silverman’s precise bound set \(n=2,\ x_0=1,\ \rho=(1+\delta\epsilon)^{-1}\); for \(0\le\delta\le1\) the margin is
\(\epsilon+\rho-1=[\epsilon(1-\delta)+\delta\epsilon^2]/(1+\delta\epsilon)>0\).
The target holds with the radical in place of the prime-to-\(S\) part, and even \(\delta=1\) follows at each fixed \(\epsilon>0\) with strict margin, not by taking a limit of constants.

## Effective upper bound

Blow up \(P_0=[1:\cdots:1]\) on \(\mathbb P^n\). This is the graph closure of the linear projection defined by the differences, in \(\mathbb P^n\times\mathbb P^{n-1}\). With \(H_0,L\) the two hyperplane pullbacks, the exceptional divisor is \(E\sim H_0-L\). The pullback \(B\) of the coordinate boundary is reduced normal crossings because the center is disjoint from it over \(\mathbb Z\), and \(K_X+B\sim(n-1)E\). At a rational lift, with \(g\) the gcd of the differences, exact projective presentations give \(h_E=h_0-h_1\), where \(h_0=\log H\) and \(h_1=\log(\max_i|x_i-x_0|/g)\). Thus \(h_E\ge\log g-\log 2\). Present \(h_{K_X+B}\) as \((n-1)h_E\) via the corresponding powers.

The truncated nonarchimedean count on \(B\) is \(\log R\), \(R=\operatorname{rad}'_S(x_0\cdots x_n)\) (or smaller if more places are omitted): the support of \(B\) is the inverse image of the coordinate boundary on the integral blowup, and reduction of the primitive vector hits it exactly when one coordinate is zero modulo \(p\). In particular, one counts a prime only once even at a crossing.

For integers \(q>p>0\) set \(\sigma=p/q\). The graph embedding makes \(A=qH_0-pE=(q-p)H_0+pL\) ample, and product monomials of the generating sections present exactly \(h_A=qh_0-ph_E\). Apply [OpenAI Theorem A, pinned lines 223–287](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287) over \(\mathbb Q\), degree bound 1, tolerance \(\kappa/q\), \(\kappa>0\) rational. Prescribe an integer additive constant \(C\le-(n-1+\kappa\sigma)\) using the theorem’s explicit positive-dimensional clause; \(C\) absorbs the \(\log2<1\) comparison. Hence
\[
(n-1+\kappa\sigma)\log g\le\kappa\log H+\log R
\]
away from the computed exception. If \(0<\rho<1/(n-1)\), set \(\kappa=\epsilon/\rho\), \(\sigma=(1-(n-1)\rho)/\epsilon\), which lies in \((0,1)\). If \(\rho\ge1/(n-1)\), set \(\sigma=1/2\) and use a small positive rational \(\kappa\). For real exponents in the strict range choose smaller rational exponents still in the range. Project the exceptional subset by projective elimination (its dimension is smaller than \(n\)); add the coordinate hyperplanes and center. Clear denominators of a nonzero equation for a containing hypersurface. Its dehomogenization at \(x_0=1\) is nonzero.

## Sharpness

Choose a line \(x_1=1+t,\ x_i=1+v_i t\) (\(i\ge2\)), all integer \(v_i\ge1\) and \(v_2\equiv2\pmod3\), not contained in the proposed exceptional set. Such lines have Zariski-dense union because the direction vectors form a product of infinite subsets and the parametrization has a rational inverse away from \(t=0\). For each \(L\), take \(t=2^j-1\) with \(j\) arbitrarily large and \(2^j\equiv(v_2-1)v_2^{-1}\pmod{3^L}\). This is possible because \(2\) generates those units (its order follows from \(v_3(2^{2m}-1)=1+v_3(m)\)). Then \(3^L\mid x_2\), the gcd is \(t\ge H/(1+\max_i v_i)\), and \(\operatorname{rad}'_S(x_1\cdots x_n)\le 2 H^{n-1}/3^{L-1}\). The points are outside the exceptional set for sufficiently large \(j\) on this line. At the endpoint \(\rho_0=(1-\epsilon)/(n-1)>0\), the right side of the desired inequality is at most \(2^{\rho_0}H/3^{(L-1)\rho_0}\), which rules out every fixed constant as \(L\) grows. Since \(R\ge1\), smaller exponents fail too.

## Related Work

- Bugeaud–Corvaja–Zannier (Math. Z. 243, 2003) concern powers of fixed multiplicatively independent integers. [Corvaja–Zannier](https://arxiv.org/abs/math/0311030) (Monatsh. Math. 144, 2005) and Levin (Invent. Math. 215, 2019) cover finitely generated multiplicative groups / \(S\)-units, not arbitrary integers with their unrestricted prime-to-\(S\) part.
- [Yasufuku, GCD inequalities inspired by Vojta’s conjecture](https://doi.org/10.1007/s00605-024-02018-1), Theorem 3, first online 2024, journal 2025, has weaker analogous exponents. [Yasufuku, GCD inequalities arising from codimension-2 blowups](https://doi.org/10.1112/blms.70349), BLMS 2026 Theorem 1.2, has a fixed input-dependent positive height threshold. [Goel’s effective elliptic gcd](https://hexagonmath.org/2612.01095v1) concerns elliptic denominators; it is not Silverman’s Example 1. The blowup construction is Silverman’s. The deduction here uses the effective *truncated* form and gives exact sharpness for the stronger radical formulation; it is not a coprimality result for exponential sequences.
- Quantifier check: no uniform exceptional polynomial can work for all finite \(S\) simultaneously, \(\epsilon<1\). Choose a line \((a,b)=(1+t,1+vt)\) not contained in it and choose \(S\) containing the primes of \(ab\) after choosing arbitrarily large \(t\). Then the prime-to-\(S\) part is \(1\), the gcd is \(t\), and the height is comparable to \(t\).

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the deduction and drafted this note. The OpenAI theorem is an explicit external input. No Lean formalization of this deduction is claimed.

## AI Reviewers

OpenAI Dot independently checked the projective height comparison, parameter range, and endpoint counterexamples.
