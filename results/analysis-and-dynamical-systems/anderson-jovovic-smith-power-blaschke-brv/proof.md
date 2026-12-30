# Uniform radial variation of power-law Blaschke products (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For every real $s>1$, the Blaschke product with zeros $1-n^{-s}$ has uniformly bounded radial variation, although it is not uniformly Frostman. This resolves the specific uncertainty about the square-law zero sequence in Anderson, Jovovic and Smith's 2014 article, reproduced in their 2024 archival version. The argument uses a half-plane transformation and the damping supplied by many comparable zero scales.

## Original question
For an analytic function $g$ on the unit disk $\mathbb D$, put
$$
 V(g,\theta)=\int_0^1 |g'(re^{i\theta})|\,dr.
$$
The class $\mathrm{BRV}$ consists of $g$ with $\sup_\theta V(g,\theta)<\infty$. A Blaschke product with zeros $(a_n)$ is uniformly Frostman when
$$
 \sup_\theta\sum_n\frac{1-|a_n|}{|a_n-e^{i\theta}|}<\infty.
$$
In Section 4, immediately after Problem 4.3 of [Anderson, Jovovic and Smith (2014)](https://doi.org/10.1007/s00020-014-2161-x), Anderson, Jovovic and Smith consider the zeros $1-1/n^2$. They observe that every radius has rectifiable image, but say that *it is not clear that there is a uniform bound for their arc-lengths*. The same question appears on p. 14 of the 2024 archival version. We settle this particular question for all real powers $s>1$, without claiming the zero-sequence characterization requested in Problem 4.3.

## The uniform estimate
**Theorem.**
For every $s>1$, the Blaschke product $B_s$ with zeros $a_n=1-n^{-s}$, $n\ge1$, belongs to $\mathrm{BRV}$ and is not uniformly Frostman.

**Proof.**
First omit the zero $a_1=0$. The remaining product
$$
 B(z)=\prod_{n\ge2}\frac{a_n-z}{1-a_nz}
$$
converges by the Blaschke condition $\sum_n n^{-s}<\infty$. At $\theta=0$ every summand of the Frostman sum equals one, so this sum diverges.

Use the Cayley map $w=(1+z)/(1-z)$ into the right half-plane and set
$$
 x=\operatorname{Re}w,\quad R=|w|,\quad
 \beta=1/s,\quad b_n=2n^s-1,\qquad
 F_n(w)=\frac{b_n-w}{b_n+w}.
$$
Thus $B(z)=P(w)=\prod_{n\ge2}F_n(w)$. For $x>0$,
$$
 1-|F_n(w)|^2=\frac{4b_nx}{|b_n+w|^2},\qquad
 |F_n'(w)|=\frac{2b_n}{|b_n+w|^2}.
$$
In particular $|F_n(w)|\le1$. For sufficiently large $R$, the interval $[R,2R]$ contains at least $c_s R^\beta$ of the numbers $b_n$, even if one index is deleted: this follows from the difference
$$
 \left(\frac{2R+1}{2}\right)^\beta-
 \left(\frac{R+1}{2}\right)^\beta
 \sim (1-2^{-\beta})R^\beta.
$$
For these indices $|b_n+w|\le3R$, and hence
$|F_n(w)|\le\exp(-2x/(9R))$.
The product of all factors except any one in a finite product containing the whole interval is therefore bounded by $\exp(-c xR^{\beta-1})$. We use this estimate in the product rule rather than a logarithmic derivative, so the estimate remains valid at zeros.

Since $|b_n+w|^2\ge b_n^2+R^2$, splitting the derivative sum at $b_n=R$ gives
$$
 \sum_{n\ge2}|F_n'(w)|
 \le\sum_{n\ge2}\frac{2b_n}{b_n^2+R^2}
 \le C R^{\beta-1}.
$$
Indeed the initial $O(R^\beta)$ terms are each at most $2/R$, and the remaining sum is bounded by $C\sum_{n>((R+1)/2)^\beta}n^{-s}=O(R^{\beta-1})$. Constants here and below may depend on $s$. Apply the product rule to finite products containing the entire interval of comparable scales and pass to the limit by locally uniform convergence of the products and their derivatives. We obtain, for $R\ge R_0$ with $R_0\ge4$,
$$
 |P'(w)|\le C R^{\beta-1}\exp(-c xR^{\beta-1}).
$$
For bounded $R$ we instead have the uniform bound $\sum_{n\ge2}2/b_n$ for $|P'(w)|$.

On a radius $z=re^{i\theta}$, write
$$
 t=1-r,\quad h=|\sin(\theta/2)|,\quad q=t^2+h^2,
 \quad \gamma=1+\beta.
$$
When $R\ge R_0$, the inequality $|1-z|\le 2/R$ implies $r\ge1/2$ and $|1+z|\ge3/2$. Consequently
$$
 |1-z|^2=t^2+4rh^2\asymp q,\quad
 R\asymp q^{-1/2},\quad x=\frac{(1+r)t}{|1-z|^2}\asymp t/q,
 \quad |w'(z)|\asymp q^{-1}.
$$
The implicit constants are uniform in $r,\theta$. By the half-plane estimate,
$$
 |B'(z)|\le C q^{-\gamma/2}
 \exp(-c t q^{-\gamma/2}).
$$
For $R<R_0$ the derivative is bounded, because $|w'(z)|=|w+1|^2/2$ and $P'$ is bounded there.

If $t\ge h$, then $q\asymp t^2$ and the derivative is bounded by
$$
 C t^{-1-\beta}\exp(-c' t^{-\beta}).
$$
Its integral over $(0,1]$ is finite, by the substitution $u=t^{-\beta}$. If $0<t\le h$ with $h>0$, then $q\asymp h^2$ and the derivative is bounded by
$$
 C h^{-\gamma}\exp(-c't h^{-\gamma}).
$$
Its integral over $(0,h]$ is at most $C/c'$. When $h=0$ this second region is empty. The two estimates apply on the portion $R\ge R_0$; together with the bounded-$R$ region they prove the uniform bound independently of $\theta$, including the ray containing the accumulating zeros. Finally, adjoining the zero at the origin multiplies $B$ by a unimodular constant times $z$; since $|B|\le1$, this increases the uniform variation bound by at most one.
∎

The consecutive zeros have pseudohyperbolic separation tending to zero: their difference is $O(n^{-s-1})$ while $1-a_na_{n+1}\ge n^{-s}$. The theorem is thus compatible with Proposition 2.7 of [Anderson, Jovovic and Smith (2014)](https://doi.org/10.1007/s00020-014-2161-x), which excludes interpolating Blaschke products with zeros in a nontangential region.

## Related results and scope
The square-law product is classical. Samuelsson [Samuelsson (1968)](https://doi.org/10.1007/BF02590994) (pp. 477–478, 482) cites Frostman's 1935 thesis Frostman (1935) (p. 109) for this exact sequence and its zero radial limit at 1. Samuelsson studies nontangential behavior, including Theorem 2.1 and the discussion following Theorem 2.8; these estimates do not supply the uniform integral over all angles established here. Our use of Frostman's thesis is through Samuelsson's attribution.

Cargo's 1961 work [Cargo (1961)](https://doi.org/10.1112/jlms/s1-36.1.424), as cited in [Anderson, Jovovic and Smith (2014)](https://doi.org/10.1007/s00020-014-2161-x) (p. 4), characterizes bounded radial variation for all subproducts by the uniform Frostman condition. This is different from the condition for the single product considered here. We have not consulted the full Cargo papers of 1961 and 1963 Cargo (1963); the latter is concerned in particular with pointwise segmental variation. Cima and Mortini [Cima and Mortini (2017)](https://doi.org/10.1186/s40627-016-0008-8) (Question 25(4)) ask whether the square-law product is a one-component inner function. Reijonen [Reijonen (2019)](https://doi.org/10.5186/aasfm.2019.4434) (Theorem 1 and Example 2(a)) proves this property for all $s>1$. One-componentness is different from $\mathrm{BRV}$: Reijonen's geometric-zero examples include interpolating nontangential products excluded by Proposition 2.7 of [Anderson, Jovovic and Smith (2014)](https://doi.org/10.1007/s00020-014-2161-x).

The broader existence of non-uniformly-Frostman Blaschke products in $\mathrm{BRV}$ follows from earlier theory. Indeed the atomic singular inner function $S(z)=\exp(-(1+z)/(1-z))$ satisfies
$$
 |S'(z)|=\frac{2e^{-x}}{|1-z|^2}.
$$
For $R\ge4$ the same two-region argument with $\gamma=2$ proves uniform radial variation; the derivative is bounded on $R<4$. Mortini and Nicolau [Mortini and Nicolau (2004)](https://mat.uab.cat/ artur/data/Frostmanshiftsofinnerfunctions2004.pdf) (p. 287) explicitly show that every nonzero Frostman shift
$$
 T_a(z)=\frac{a-S(z)}{1-\overline a S(z)},\qquad 0<|a|<1,
$$
is an interpolating Blaschke product. The shift map has derivative bounded by $(1+|a|)/(1-|a|)$ on the disk, so $T_a\in\mathrm{BRV}$. Its radial limit at 1 is $a$, which is not unimodular; it therefore fails the uniform Frostman condition by the classical Frostman radial-limit implication. It is infinite, since a finite Blaschke product is unimodular at 1. Its zeros solve $e^{-w}=a$, unlike the real power-law zeros above. Thus generic existence alone is not claimed as a new result.

Smith, Stolyarov and Volberg [Smith, Stolyarov and Volberg (2017)](https://doi.org/10.1016/j.aim.2017.04.028) resolve neighboring integration-operator and symbol questions. Those results do not settle the named square-law product. The present note addresses only the specific uniform arc-length question, not the general characterization in Problem 4.3.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof, and related literature.
