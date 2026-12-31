# Semi-smooth operators at full essential norm (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 27 December 2026; revised 31 December 2026

## Abstract

We prove that no nonzero operator with Hilbert domain and full
essential norm is semi-smooth in the sense of Wójcik (2020),
answering his question for operators between real Hilbert spaces.
Three orthogonal norming subspaces yield an explicit failure of
additivity of the mean of the one-sided norm derivatives. The proof
works for real or complex Hilbert domains and arbitrary normed
codomains. Together with Wójcik's strict-gap theorem this completes
the classification between real Hilbert spaces of dimensions at least two.

For normed spaces over the same field, let $\mathcal L(H,E)$
and $\mathcal K(H,E)$ denote the spaces of bounded linear and compact
operators. Write $\|A\|_{\mathrm e}=\operatorname{dist}(A,\mathcal K(H,E))$
for the essential norm of $A\in\mathcal L(H,E)$. Wójcik [Wójcik (2020), Theorem 2](https://doi.org/10.7153/oam-2020-14-59)
characterized semi-smooth operators between real Hilbert spaces of
dimensions at least two under the strict gap $\|A\|_{\mathrm e}<\|A\|$. He left the complementary case open:
> “However, the case $\operatorname{dist}(A,\mathcal K(H_1,H_2))=\|A\|$
> remains an open problem.”

Source: [Wójcik (2020), §4, p. 958](https://files.ele-math.com/articles/oam-14-59.pdf#page=8).

For bounded operators $A,B:H\to E$, use the norm derivatives

$$
 \rho'_\pm(A,B)=\|A\|\lim_{t\to0^\pm}\frac{\|A+tB\|-\|A\|}{t},
 \qquad \rho'=\tfrac12(\rho'_++\rho'_-),
$$

where $t$ is real even in the complex case. Both one-sided limits
exist by convexity of $t\mapsto\|A+tB\|$ and the Lipschitz bound
$\big|\|A+tB\|-\|A\|\big|\le |t|\|B\|$. Semi-smoothness means
additivity of $B\mapsto\rho'(A,B)$, as in [Wójcik (2020), Section 2](https://doi.org/10.7153/oam-2020-14-59);
this is not the Newton-method notion of semismoothness.

**Theorem 1.**
Let $H$ be a real or complex Hilbert space and $E$ a normed space over
the same field. Among operators $A\in\mathcal L(H,E)$ satisfying
$\|A\|_{\mathrm e}=\|A\|$, the only semi-smooth operator is zero.

**Proof.**
Put $a=\|A\|$. If $A=0$, the prefactor in the derivative makes both
one-sided derivatives vanish, and $\|A\|_{\mathrm e}=0$. Assume
henceforth that $a>0$. For any finite-dimensional subspace $M$ with
orthogonal projector $P_M$, the operator $AP_M$ is compact. Thus

$$
 a\le\|A-AP_M\|=\|A|_{M^\perp}\|\le a.
$$

This elementary estimate is the same compact-projection step used
in essential-norm characterizations; see Chandler-Wilde and
Spence [Chandler-Wilde–Spence (2022), Lemma 2.6](https://doi.org/10.1007/s00211-021-01256-x) for separable Hilbert-space operators.
Choose recursively an orthonormal sequence $(x_n)_{n\ge0}$ in the
orthogonal complements of the previous finite spans, satisfying
$\|Ax_n\|>a-1/(n+1)$. The equality above makes this possible
without any norm-attainment or separability assumption.

Split the sequence into three infinite subsequences, and let $U,V,W$
be their closed spans. They are mutually orthogonal and $A$ has
restriction norm $a$ on each of them. Let $P$ and $Q$ be the
orthogonal projections onto $U$ and $V$; let $R=I-P-Q$ be the
projection onto $(U\oplus V)^\perp$, which contains $W$. Therefore

$$
 \|A(rP+sQ+uR)\|=a\max\{|r|,|s|,|u|\}
 \qquad (r,s,u\in\mathbb R).
\tag{1}$$

Indeed, Pythagoras bounds the norm of the diagonal factor by the
maximum on the right, and testing on the norming sequences in $U,V,W$
gives each matching lower bound. No orthogonality of the images
under $A$ is needed.

Now set $B=A(P-Q)$ and $C=A(R-Q)$. With $|t|<1/2$, formula (1)
gives

$$
 \|A+tB\|=\|A+tC\|=a(1+|t|),
 \qquad
 \|A+t(B+C)\|=\begin{cases}
  a(1+t),&t\ge0,\\
  a(1-2t),&t\le0.
 \end{cases}
$$

All three diagonal coefficients are positive for these $t$; the
coefficients of $A+t(B+C)$ are $1+t,1-2t,1+t$.
Taking one-sided derivatives gives

$$
 \rho'(A,B)=\rho'(A,C)=0,
 \qquad \rho'(A,B+C)=-a^2/2\ne0,
$$

which contradicts additivity.
$\square$

The coefficients $(1,-1,0)$ and $(0,-1,1)$ already appear in
Wójcik's obstruction for a norm-attaining subspace of dimension at
least three [Wójcik (2020), Equations (7)–(8), pp. 956–957](https://doi.org/10.7153/oam-2020-14-59). The same
pattern appears in Deręgowska, Gryszka, Gryszka and Wójcik's
proof for functions with at least three maximizers
[Deręgowska et al. (2022), Theorem 3.5](https://doi.org/10.1007/s00025-021-01545-9). Here the full essential norm supplies
three norming subspaces even when there are no norm-attaining
vectors; the diagonal norm identity avoids any restriction on the
target norm.

**Consequence for real Hilbert spaces.**
For $H,E$ real Hilbert spaces of dimensions at least two, define
$M(A)=\{x\in H:\|x\|=1,\ \|Ax\|=\|A\|\}$. Since
$\|A\|_{\mathrm e}\le\|A\|$, the theorem and Wójcik's earlier
strict-gap classification [Wójcik (2020), Theorem 2, p. 954](https://doi.org/10.7153/oam-2020-14-59) give

$$
 A\text{ is semi-smooth}\quad\Longleftrightarrow\quad
 \begin{cases}
 A=0,\ \text{or}\\
 \|A\|_{\mathrm e}<\|A\|\ \text{and}\ \dim\operatorname{span}M(A)\le2.
 \end{cases}
$$

The strict-gap classification is an earlier result, not a new theorem
of this note.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/fd33f1b3a20310f3998af2a7609876654ec1e592/results/analysis/wojcik-full-essential-norm-semismooth-operators/lean) verifies the full essential-norm theorem for
real and complex Hilbert domains and normed targets, using the actual
operator norm, compact-operator distance and real one-sided limits.
It constructs the orthonormal sequence, orthogonal projections,
diagonal norm identity and exact derivative values. All eight modules
were independently replayed with Lean 4.33.1 and Mathlib. The new
theorem has no additional mathematical hypotheses. The separate
combined real-Hilbert classification takes Wójcik's published
strict-gap theorem [Wójcik (2020), Theorem 2](https://doi.org/10.7153/oam-2020-14-59) as an explicit mathematical
input; its application, not the older theorem itself, is checked.

## AI Usage
OpenAI Dot developed the orthogonal norming-subspace argument
extending Wójcik's obstruction and produced its formalization.

## AI Reviewers
Separate AI research and formalization reviewers checked the source,
operator norm equalities, derivative signs, precise scope and the
explicit prior input for the companion classification. The independent
Lean replay checked all eight modules and their axioms.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/wojcik-full-essential-norm-semismooth-operators/note.pdf)
used the same norming-subspace argument. This revision makes the
diagonal norm identity explicit, taking the third projection to be the
orthogonal complement of the first two as in the formalization,
and records the earlier function-space analogue and exact verification
scope. The real-Hilbert answer and the classification are unchanged.

## References

See [bibliography](refs.bib).
