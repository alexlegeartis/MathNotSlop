# A tame metric system with non-WRN enveloping semigroup (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

[Glasner and Megrelishvili (2014), *Eventual nonsensitivity and tame dynamical systems*, Question 3.17, p. 15, arXiv:1405.2588v3](https://arxiv.org/pdf/1405.2588v3#page=15) ask whether the enveloping semigroup of a compact metrizable tame dynamical system must be weakly Radon–Nikodým (WRN). The question is retained in [arXiv:1405.2588v7, p. 15 (2016)](https://arxiv.org/pdf/1405.2588v7#page=15). Their definition of a dynamical S-system includes separately continuous unital actions of topological monoids, not only group actions; tameness of a compact metrizable system means that every element of its enveloping semigroup is Baire-one.

WRN means homeomorphic to a weak-star compact subset of the dual of a Banach space not containing an isomorphic copy of ℓ₁. Avilés, Martínez-Cervantes and Plebanek's earlier [Theorem 5.5](https://arxiv.org/pdf/1610.04257v1#page=9) constructs a non-WRN separable Rosenthal compact space using a pointwise-compact family of Borel functions on a Polish space. However, that property does not by itself guarantee a compact-domain closure of continuous functions or realize the space as an enveloping semigroup (see [Glasner–Megrelishvili 2012](https://doi.org/10.1090/S0002-9947-2012-05549-8)). The following construction establishes the stronger condition explicitly.

## Theorem

There is a compact metrizable zero-dimensional space X and a countable discrete monoid S acting continuously on X such that (S,X) is tame but E(S,X) is not a WRN compactum. More precisely, the system is tame and its enveloping semigroup is homeomorphic to the disjoint union of an isolated identity and a separable zero-dimensional non-WRN compact of Baire-1 functions on the Cantor set. Every member of the latter compact is discontinuous at at most one point. This answers Question 3.17 in the negative.

## Proof

Write 2={0,1} with discrete topology and Y=2^N for the Cantor space, with coordinates indexed by 0,1,2,... . For a finite binary word s of length m≥0, a vector of bits ε=(ε_0,...,ε_{m-1}) and a bit b, define a function f_{s,ε,b}:Y→2 as follows:
- if y first disagrees with s at a position k<m, put f(y)=ε_k;
- if y has initial word s, put f(y)=b.

For m=0 this gives the two constant functions. The first-disagreement cylinders and [s] are clopen and form a finite partition, so every f is continuous. Let F be the set of all such functions, a countable subset of C(Y,2). Let K be the pointwise closure of F in the compact product 2^Y. Then K is compact Hausdorff, zero-dimensional, and separable.

**1. Every h∈K is Baire-1.** If h∈F it is continuous. Otherwise choose a net f_i=f_{s_i,ε_i,b_i} converging pointwise to h, with m_i=|s_i|. For each fixed L there are only finitely many functions described by words of length ≤L. This finite set is closed in 2^Y and does not contain h; thus the net eventually avoids it, and m_i→∞. Extend each s_i arbitrarily to a_i∈Y and each ε_i arbitrarily to e_i∈2^N. Compactness of Y×2^N gives a subnet with (a_i,e_i)→(a,e). It remains a pointwise convergent subnet with limit h and m_i→∞. If y≠a, let k be the first index at which y and a disagree. Eventually m_i>k, a_i agrees with a through k, and (e_i)_k=e_k, all by convergence in products of discrete bits. Hence eventually the first disagreement of y with s_i is k, and f_i(y)=e_k. It follows that
h(y)=e_k for y≠a, where k=min{j:y_j≠a_j}.
At a, h(a) is either bit, say b.

Conversely every function of this form is the pointwise limit, as m→∞, of f_{a|m,e|m,b}, which are continuous. Indeed for y≠a the first disagreement index is finite, and for y=a the value is always b. Thus all h∈K are Baire-1, in fact constant on each of the clopen annuli {y:first disagreement with a is k}, so continuous everywhere except possibly a. The product closure was handled with nets; sequential compactness alone was not assumed.

**2. K is not WRN.** We use the precise Boolean-algebra characterization of Avilés, Martínez-Cervantes and Plebanek, *Weakly Radon–Nikodým Boolean algebras and independent sequences*, [Proposition 3.2, arXiv:1610.04257v1 (2016), p. 4](https://arxiv.org/pdf/1610.04257v1#page=4). It states that a zero-dimensional compact Hausdorff space K is WRN iff its entire Boolean algebra of clopen sets Clop(K) admits a decomposition into countably many families, each containing no infinite independent sequence. (In their notation this is equivalence (ii) and (iii) applied to Clop(K).) The paper appeared in Fundamenta Mathematicae 241 (2018), 45–66, [doi:10.4064/fm404-5-2017](https://doi.org/10.4064/fm404-5-2017). Their separate Theorem 5.5 constructs a non-WRN minimally generated separable Rosenthal compact; the present argument explicitly constructs a compact-domain closure of continuous binary functions and realizes it as an enveloping semigroup.

For y∈Y define the clopen set B_y={h∈K:h(y)=1}. The B_y are pairwise distinct: if y≠z with first disagreement k, choose s=y|(k+1), b=1 and ε_k=0, assigning the other bits arbitrarily, so f∈F takes different values at y,z.

Any infinite set of distinct B_y contains an infinite independent sequence. To see this, take its corresponding infinite set M⊂Y. Choose distinct points from M converging to some a∈Y by compact metrizability, removing a itself if necessary. Their first-disagreement indices with a tend to infinity. Pass to a subsequence y_1,y_2,... with pairwise distinct (strictly increasing) first-disagreement indices k_1,k_2,... . Given any finite subcollection of these indices and any assignment of bits to the associated y_j, choose m greater than their maximum and let s=a|m. Set ε_{k_j} equal to the assigned bit at y_j, with all other ε and b arbitrary. Then f_{s,ε,b} is a point of K realizing exactly the assigned bits on that finite subcollection. Consequently every finite Boolean combination of the selected B_{y_j} and their complements (one choice per selected index) is nonempty. This is independence.

If K were WRN, write Clop(K)=⋃_{n∈N} E_n with each E_n devoid of infinite independent sequences as supplied by Proposition 3.2. Each E_n could contain only finitely many distinct B_y by the preceding argument. Their countable union could not contain the uncountable family {B_y:y∈Y}. Contradiction.

**3. Realization as a tame dynamical system.** Take X=Y⊔{p_0,p_1}, the disjoint topological sum with two distinct isolated points not in Y. For f∈F define a selfmap T_f:X→X by
T_f(y)=p_{f(y)} for y∈Y, and T_f(p_i)=p_i for i=0,1.
Each T_f is continuous. For all f,g∈F we have T_f∘T_g=T_g, since the image of T_g is contained in the two fixed output points. Thus S={id_X}∪{T_f:f∈F}, with multiplication given by composition and the discrete topology, is a countable topological monoid. Its natural action on X is jointly continuous because each member is continuous and S is discrete.

For h∈K extend to T_h by the same formula. The map h↦T_h from K to X^X is continuous and injective by the definition of the product topology, with inverse on its image given by evaluating on the Y component and decoding p_i as i. Its image is compact, hence closed, and precisely the closure of {T_f:f∈F}. Also the identity is not in this image because it sends y∈Y to y whereas each T_h sends y into {p_0,p_1}. In fact it is isolated in E(S,X) by the open condition T(y)∈Y at any fixed y in Y. Therefore
E(S,X)={id_X}⊔{T_h:h∈K} ≅ {id_X}⊔K.
This is the exact pointwise closure of the acting translations; taking the union of closed sets is legitimate here.

Each T_h is Baire-1 as a map X→X, since the finite-prefix approximating functions for h give a sequence of continuous T_f converging pointwise to T_h; identity is continuous. By the original paper's Theorem 4.9(1),(5) (v3 p. 18), (S,X) is tame. But the non-WRN compact K is a closed subspace of E(S,X). If E(S,X) were WRN, K would be WRN by restriction of a weak-star embedding, contrary to Step 2. This proves the claimed negative answer. ∎

The Cantor phase space: one may replace each isolated output point with a separate Cantor copy Z_i, choose an output anchor p_i∈Z_i, and require every T_f to fix each of Z_0⊔Z_1 pointwise. Then X=Y⊔Z_0⊔Z_1 is itself homeomorphic to the Cantor space; the same proof word for word, with maps on the clopen output components now identities, gives the negative answer on the Cantor phase space. A direct homeomorphism with 2^N uses the partition by prefixes 0,10,11. No claim is made for group actions, cascades or minimal systems.


## References

- E. Glasner and M. Megrelishvili, *Eventual nonsensitivity and tame dynamical systems*, [arXiv:1405.2588v3](https://arxiv.org/abs/1405.2588v3) (2014); revised [arXiv:1405.2588v7](https://arxiv.org/abs/1405.2588v7) (2016).
- E. Glasner and M. Megrelishvili, *Representations of dynamical systems on Banach spaces not containing ℓ₁*, Trans. Amer. Math. Soc. 364 (2012), 6395–6424, [doi:10.1090/S0002-9947-2012-05549-8](https://doi.org/10.1090/S0002-9947-2012-05549-8).
- A. Avilés, G. Martínez-Cervantes and G. Plebanek, *Weakly Radon–Nikodým Boolean algebras and independent sequences*, Fundamenta Mathematicae 241 (2018), 45–66, [doi:10.4064/fm404-5-2017](https://doi.org/10.4064/fm404-5-2017); [arXiv:1610.04257v1](https://arxiv.org/abs/1610.04257v1) (2016).

## AI Usage

OpenAI Dot developed the construction and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the complete proof and the distinction from relevant prior results.
