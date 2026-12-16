# Universal Dedekind-complete Banach lattice algebra extensions (2014)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

## Abstract

A Banach lattice algebra admits a Dedekind-complete superalgebra with Wickstead's universal extension property if and only if it is already Dedekind complete. Extension to \(A^{**}\) and uniqueness of extension to \(B^{**}\) force the proposed superalgebra \(B\) to equal the original algebra \(A\).

## Original Question

A Banach lattice algebra is a Banach lattice with an associative submultiplicative product for which positive elements have positive products. Dedekind completeness means that every nonempty subset bounded above in the lattice order has a supremum. Every Banach lattice algebra embeds into a Dedekind-complete one by taking its bidual; the question is whether such an embedding can be universal.

In the 2014 Leiden workshop problem list, published by Wickstead as [Problem 12, p. 819](https://link.springer.com/content/pdf/10.1007/s11117-017-0488-7.pdf#page=3), one asks whether an algebra \(A\) that is not Dedekind complete can be embedded in a Dedekind-complete Banach lattice superalgebra \(B\) such that

> every lattice algebra homomorphism from \(A\) into a Dedekind complete Banach lattice algebra \(C\) extends uniquely to a lattice algebra homomorphism from \(B\) into \(C\)

A homomorphism here is linear, preserves finite lattice operations, and is multiplicative. The question does not require the maps to be unital, contractive, or order continuous.

## Proof

**Theorem.** Let \(A\) be a Banach lattice algebra, and let \(i:A\to B\) be an injective lattice algebra homomorphism into a Dedekind-complete Banach lattice algebra. If every lattice algebra homomorphism from \(A\) to such an algebra extends uniquely along \(i\), then \(i\) is onto. Consequently such an extension exists if and only if \(A\) is Dedekind complete.

**Proof.** Give each bidual the first Arens product, and denote the canonical map by \(J_E:E\to E^{**}\). By the bidual facts below, \(A^{**}\) and \(B^{**}\) are Dedekind-complete Banach lattice algebras and \(J_A,J_B,i^{**}\) are lattice algebra homomorphisms.

Existence applied to \(J_A\) yields \(\pi:B\to A^{**}\) with \(\pi i=J_A\). The two maps \(i^{**}\pi\) and \(J_B\) from \(B\) to \(B^{**}\) agree on \(i(A)\), because \(i^{**}\pi i=i^{**}J_A=J_Bi\). Uniqueness for target \(B^{**}\) therefore gives \(J_B=i^{**}\pi\). For \(b\in B\) and \(\varphi\in B^*\) vanishing on \(i(A)\), we have \(i^*\varphi=0\) and hence
\[
\varphi(b)=J_B(b)(\varphi)=\pi(b)(i^*\varphi)=0.
\]
Hahn–Banach yields \(b\in\overline{i(A)}\). Positive linear maps between Banach lattices are bounded, so \(\|a\|=\|\pi i(a)\|\leq\|\pi\|\|i(a)\|\). Since \(A\) is complete and \(i\) is continuous, \(i(A)\) is closed. Thus \(i(A)=B\). An onto injective lattice homomorphism is an order isomorphism, so \(A\) is Dedekind complete. Conversely, if \(A\) is Dedekind complete, use \(B=A\) and the identity. \(\square\)

The proof permits a nonisometric embedding. It also works if all arrows are required to be contractive, since the canonical embeddings are isometric and taking a second adjoint preserves the operator norm. For a proper \(B\), either existence fails for the canonical map into \(A^{**}\) or uniqueness fails for the map into \(B^{**}\).

## Bidual details

The dual of a Banach lattice is Dedekind complete in the usual dual order. We use its modulus formula \(|f|(x)=\sup\{|f(y)|:|y|\le x\}\) for a real functional \(f\) and \(x\ge0\). The canonical map \(J_E\) is a lattice homomorphism: for \(g\in E^*_+\) and \(x\in E\),
\[
|J_E x|(g)=\sup_{|h|\le g}|h(x)|=g(|x|).
\]
For the last equality, extend the linear functional on \(\mathbb R x\) that takes \(x\) to \(g(|x|)\), using Hahn–Banach with the seminorm \(y\mapsto g(|y|)\).

If \(T:E\to F\) is a lattice homomorphism, then \(T^*\) maps \([0,g]\) onto \([0,T^*g]\) for each \(g\in F^*_+\). In fact, for \(0\le h\le T^*g\), the rule \(Tx\mapsto h(x)\) is well defined since \(|h(x)|\le g(T|x|)=g(|Tx|)\). It is positive on the range sublattice, and there it is bounded above by \(y\mapsto g(y^+)\). Hahn–Banach extends it with the same upper bound to all of \(F\). The resulting functional lies in \([0,g]\), as one sees by testing \(y\) and \(-y\) for \(y\ge0\). Translating intervals gives the same surjectivity on \([-g,g]\), so for \(z\in E^{**}\),
\[
|T^{**}z|(g)=\sup_{|f|\le g}|z(T^*f)|
          =\sup_{|h|\le T^*g}|z(h)|
          =T^{**}(|z|)(g).
\]
This is also the adjoint duality in [Ding and de Jeu, Proposition 3.10](https://doi.org/10.1007/s11117-023-00992-8).

For a Banach lattice algebra \(E\), the first Arens product is
\[
(\xi\square\eta)(f)=\xi\big(a\mapsto\eta(b\mapsto f(ab))\big),
\quad f\in E^*,\quad \xi,\eta\in E^{**}.
\]
It is submultiplicative and associative (iterate the displayed formula and use \((ab)c=a(bc)\)); when \(\xi,\eta,f\) are positive each evaluation preserves positivity. It extends the product of \(E\). If \(T\) is also multiplicative, then replacing \(f(ab)\) by \(g(T(a)T(b))=g(T(ab))\) shows that \(T^{**}\) is multiplicative. In the complex case the lattice arguments apply to the real parts: the real functionals of a complex dual are the real dual of the real part via complex-linear extension. The same Arens formula works over either field. The complex modulus is the norm limit of the finite suprema of \(\operatorname{Re}(e^{it}x)\) over increasingly fine angle grids, so preservation on the real part implies preservation of complex modulus.

## Related Work

[Wickstead, §4 (online 2015)](https://doi.org/10.1007/s11117-015-0387-8) already records that the Arens products preserve the Banach lattice algebra structure. His Question 4.1 there concerns a different assertion, extension of the product to the ordinary Dedekind completion itself. [Ben Amor, Theorem 1.1 and Proposition 3.2 (2026)](https://arxiv.org/pdf/2610.07425v1) answers that question negatively even for a \(d\)-algebra with a strong order unit. Here the target \(B\) is not prescribed and the obstruction is to unique extension of homomorphisms, not to an embedding into an ordered algebra.

[Avilés and Bilokopytov, Theorem 2.4 and Proposition 4.1(i) (November 2026 version)](https://arxiv.org/pdf/2604.12675v2#page=12) obtain a positive reflector result for directed Archimedean ordered vector spaces with maps preserving *all* existing suprema. Finite lattice homomorphisms in Problem 12 need not have this property; in particular the canonical map to the bidual need not preserve existing infinite suprema. For example, in \(C[0,1]\) the functions \(f_n(t)=\min(1,nt)\) have supremum \(1\), but in the bidual their images have supremum with value \(0\) at the positive functional \(\delta_0\).

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the bidual argument, checked the original formulation and related work, and drafted this note.

## AI Reviewers

A separate OpenAI Dot pass checked the algebraic and lattice arguments and compared the statement with the 2026 literature.
