# Decidability of the ABCD-Z Problem for Two-by-Two Algebraic Matrices

**Question.** Given four $2\times2$ matrices, can one decide whether $A^iB^mC^nD^j=0$ for some nonnegative integers $i,m,n,j$? [Bell, Potapov and Semukhin (2019)](https://semukhin.name/mortality.pdf#page=3) proved the upper-triangular rational case and identified a four-term unit equation as the obstacle to treating arbitrary rational matrices.

**Answer.** Yes, even with arbitrary algebraic entries. The four terms have the form $axy+bx+cy+d$. If $a\ne0$, the equation is equivalent to

$$
(ax+c)(ay+b)=bc-ad.
$$

When the right side is a nonzero $S$-unit, both factors are $S$-units. This reduces the nontrivial diagonalizable case to the [classical two-variable unit equation](https://www.impan.pl/shop/publication/transaction/download/product/83173#page=3). A separate Galois argument deals with one Jordan block paired with a diagonalizable matrix.

**Status:** Proof via reduction. No conjectural inputs. Not formalized in Lean.

**Scope:** The four blocks occur in a fixed order. [Unrestricted matrix mortality](https://arxiv.org/abs/2611.06562) is a different problem.

**Alexey Kravatskiy** · 14 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

