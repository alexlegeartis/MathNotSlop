# Perturbative kernel and cokernel classes need not be semigroups

**Original question.** Aiena, González and Martínez-Abejón (2001), [Question 4, p. 172](https://www.bdim.eu/item?fmt=pdf&id=BUMI_2001_8_4B_1_157_0#page=18), ask whether both classes described by all compact perturbation kernels and cokernels are operator semigroups.

Let $E=\ell^\infty$, and let $\mathcal A$ be the norm closure of the ideal of operators factoring through $E$. It is a linear two-sided ideal containing the finite-rank operators, since $E\oplus_\infty E\cong E$. Its space ideal consists precisely of spaces isomorphic to complemented subspaces of $E$: if $I_X$ is approximable by factoring operators, choose $F=VU$ with $\|I_X-F\|<1$. Then $I_X=F^{-1}VU$ and $UF^{-1}V$ projects onto $U(X)$. The converse follows by factoring a complemented identity.

Finite-dimensional spaces and $E$ itself lie in this space ideal, but no infinite-dimensional Hilbert space does, because $E=C(\beta\mathbb N)$ has the classical Dunford–Pettis property, inherited by complemented subspaces, while infinite-dimensional Hilbert space does not.

Put $H=\ell^2$. Proposition 3.6 of the source already uses an isomorphic embedding $J:H\to E$ and a bounded surjection $Q:E\to H$.

For every compact $K:H\to E$, the restriction of $J$ to $\ker(J+K)$ coincides with a compact operator and is bounded below. Hence the kernel is finite-dimensional, and $J\in\mathcal A_k$. Every bounded functional $s:E\to\mathbb C$ is in $\mathcal A_k$, since any perturbation kernel is finite-codimensional and complemented in $E$. But $sJ$ has infinite-dimensional Hilbert kernel, which is not in the space ideal; composition fails.

For every bounded $t:\mathbb C\to E$, all compact perturbation ranges are finite-dimensional and complemented in $E$. The quotient is therefore in the space ideal, and $t\in\mathcal A_c$. The adjoint of $Q$ is bounded below, so for compact $K:E\to H$, $\ker(Q^*+K^*)$ is finite-dimensional by the same argument. The quotient $H/\overline{(Q+K)(E)}$ has this finite-dimensional dual and thus is finite-dimensional: $Q\in\mathcal A_c$. But $Qt$ has rank at most one and infinite-dimensional Hilbert cokernel. Hence this composition also fails.

**General necessary conditions.** For any operator ideal, composition stability of the kernel class forces its space ideal to be hereditary under closed subspaces: compose any such embedding into a space in the space ideal with the zero map to scalars. Composition stability of the cokernel class forces quotient stability by composing the zero map from scalars with the quotient map. No sufficiency is claimed.

Classical Dunford–Pettis facts and the source's embedding/quotient facts are credited. The associated perturbative descriptions for particular ideals and invertibility modulo an ideal are distinct. See the [PDF](note.pdf) and [references](refs.bib) for details.

