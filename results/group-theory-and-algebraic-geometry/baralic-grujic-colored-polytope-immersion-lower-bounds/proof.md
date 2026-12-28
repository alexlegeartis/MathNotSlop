# Immersion and embedding lower bounds over every properly colored simple polytope (2014)

## Original question and scope

Baralić and Grujić's Conjecture 1 in the first arXiv version (2014), interpreted in the properly colored setting explicitly stated in Section 4, asks for small covers and quasitoric manifolds over each properly n-colored simple n-polytope with immersion dimension at least 2dn−dα(n) and embedding dimension at least 2dn−dα(n)+1, where d=1 or 2 and α(n) counts the binary ones of n.

[Original v1, p.4](https://arxiv.org/pdf/1406.4722v1#page=4) asks the lower bounds, with the properly colored interpretation explicit in [Section 4, p.8](https://arxiv.org/pdf/1406.4722v1#page=8). The later [v2, p.5](https://arxiv.org/pdf/1406.4722v2#page=5) and journal p.483 strengthen the small-cover inequalities to equalities. Only the 2014 lower-bound question is completely addressed here.

## Transfer theorem

Let P be a simple polytope properly colored with n colors. Fix its vertex and its incident facets H_i of color i. In the cube Q let A_i,B_i be opposite facets. Given a characteristic map λ_Q (integer for a quasitoric manifold, mod two for a small cover), assign λ_Q(A_i) to H_i and λ_Q(B_i) to all other facets of color i. Each vertex of P contains one facet of every color, so the assigned columns form the same basis as at a cube vertex. This defines a characteristic manifold M^{dn} over P.

Use mod-two cohomology. The Davis–Januszkiewicz presentation for Q has classes a_i,b_i, monomial relations a_i b_i=0 and the row relations of λ_Q. For P write h_i=x_{H_i} and y_i=Σ_{c(F)=i,F≠H_i} x_F, where x_F denotes the facet class. The assignment a_i↦h_i, b_i↦y_i respects monomial relations because distinct facets of a color are disjoint, and the row relations by construction. Thus it gives Φ:H*(N;F₂)→H*(M;F₂).

The product a_1⋯a_n is the top class of the cube manifold. Its image h_1⋯h_n is the top class of M: the incident characteristic submanifolds intersect transversely at the unique point over the chosen vertex. Hence Φ is injective by mod-two Poincaré duality on the cube manifold: any nonzero homogeneous class has a complementary-degree class whose product is the top class.

Because distinct same-color facet classes multiply to zero, ∏_{c(F)=i,F≠H_i}(1+x_F)=1+y_i. The Davis–Januszkiewicz formula gives w(M)=∏_i(1+h_i)(1+y_i)=Φ(w(N)), and on taking inverses, the total dual class satisfies w̄(M)=Φ(w̄(N)). All nonzero dual classes of N transfer.

## Cube blocks and parity

The needed power-of-two and binary products of cubes are known from Baralić (2013, Corollary 15; 2014 cube paper) and Baralić–Grujić (2014). Here is a direct check of their block calculation.

On an m-cube choose λ(A_i)=e_i+⋯+e_m, λ(B_i)=e_i. Row and monomial relations are b_i=u_1+⋯+u_i and u_i²=(u_1+⋯+u_{i−1})u_i, where u_i=a_i. Change to t_i=u_1+⋯+u_i, t_0=0; the equivalent relations are t_i²=t_{i−1}t_i. The quotient has the squarefree basis by successive monic quadratic adjunction, and w(N_m)=∏_{i=1}^{m−1}(1+t_i). Its inverse is supported on the first m−1 variables. Set k=m−1. The degree dk component is a sum of monomials ∏t_i^{e_i}, ∑e_i=k.

If a prefix ∑_{i≤j}e_i>j, the corresponding product vanishes in the first j generators. Otherwise, reducing backwards using t_i²=t_{i−1}t_i leaves one copy of each t_i: at step i the current exponent is i−∑_{j<i}e_j≥1. So the monomial contributes the product t_1⋯t_k. Such nonnegative exponent lists are counted by C_k, the Catalan number, via one up-step then e_i down-steps for each i. Pairing terms in its recurrence modulo two gives C_0=1, C_k even for positive even k, and C_k≡C_{(k−1)/2} for odd k. Hence C_k is odd exactly for k=2^r−1. For a power-of-two m the highest nonzero dual class has degree d(m−1), including m=1 with the degree-zero class 1.

Write n as the sum of its distinct binary powers m_1,…,m_s, s=α(n). The product characteristic manifold N over the n-cube has by Künneth and Whitney multiplication a highest nonzero dual class in degree ∑d(m_i−1)=d(n−α(n)), the tensor product of the block top dual classes. By the transfer theorem, this class is nonzero on M over the arbitrary specified P.

## Bounds

For a closed D-manifold a nonzero dual Stiefel–Whitney class in degree q forces immersion dimension at least D+q by the normal-bundle rank, and embedding dimension at least D+q+1 by vanishing of the top normal class in a Euclidean embedding. In the q=0 embedding case use compactness and invariance of domain. Set D=dn, q=d(n−α(n)). This is exactly the original two lower bounds for both d=1 and d=2. Cohen's theorem additionally gives the small-cover immersion equality for n>1. The later embedding equality is not claimed.

## References

- [Baralić–Grujić, original 2014 v1](https://arxiv.org/pdf/1406.4722v1#page=4), especially Sections 3.2 and 4; [2016 revised publication](https://doi.org/10.1070/SM8401).
- [Baralić, 2013 thesis, Corollary 15](https://fedorabg.bg.ac.rs/fedora/get/o:10140/bdef:Content/download#page=136), and [cube calculation, arXiv:1304.5924](https://arxiv.org/abs/1304.5924v1).
- [Davis–Januszkiewicz, 1991](https://doi.org/10.1215/S0012-7094-91-06217-4), cohomology presentation, characteristic manifolds and total Stiefel–Whitney class.
- Milnor–Stasheff, *Characteristic Classes* (1974); Cohen, *The immersion conjecture for differentiable manifolds*, Ann. Math. 122 (1985), 237–328.
- [Choi–Jang–Yoon, 2026](https://arxiv.org/pdf/2604.13437v1#page=4), related general pullbacks of small covers and Stiefel–Whitney consequences from the simplex. The above cube-specific transfer is used for the characteristic-class lower bounds.

## AI Usage

OpenAI Dot developed the characteristic cohomology transfer and the independent parity argument for the known cube calculation.

## AI Reviewers

Independent OpenAI Dot review checked the exact 2014 and 2016 formulations, characteristic-pair construction, cohomology injection, dual classes, parity proof, characteristic-class obstructions, and scoped prior-art searches. No human peer review or formal verification is claimed.


## Related Work

The preceding proof credits the exact primary source and the classical ingredients; the contribution concerns the precisely stated original question and scope above.
