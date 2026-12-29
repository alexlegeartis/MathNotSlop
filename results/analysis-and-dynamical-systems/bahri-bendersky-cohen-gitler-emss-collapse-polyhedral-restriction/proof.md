# Eilenberg–Moore Collapse Can Fail Under Polyhedral Restriction (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Bahri, Bendersky, Cohen and Gitler, [*On problems concerning moment-angle complexes, and polyhedral products* (2013), Question 5 p. 255/PDF9](https://mathnet.ru/php/getFT.phtml?jrnid=mmo&paperid=547&what=fullt&option_lang=eng), [English translation DOI](https://doi.org/10.1090/S0077-1554-2014-00215-6). The question uses the usual homotopy-fibration convention for the restricted map; its preceding Question 4 describes the polyhedral inclusion to the product of classifying spaces as a fibration. We answer Q5 only.

> Does the Eilenberg–Moore spectral sequence for the fibration $Z(K;(X,*))\to B$ collapse at $E_2$?

## Theorem

For every coefficient field k, there exist a simply connected finite based CW complex X, a fibration f:X²→B with simply connected B, and a simplicial complex K on two vertices, such that the cohomological Eilenberg–Moore spectral sequence for f collapses at E₂ while that for the restricted map Z(K;(X,*))→B does not collapse at E₂. In fact one fixed construction works over every field.

Take Y=S²∨S² with based inclusions ι₁,ι₂, attach a single 5-cell along the iterated Whitehead product α=[ι₁,[ι₁,ι₂]]∈π₄(Y), and write X=Y∪_α e⁵. Set B=X, let f:X×X→X be projection onto the first coordinate, and take K={∅,{1},{2}}, namely two isolated vertices. Then Z(K;(X,*))=X∨X, and the restriction p:X∨X→X is the identity on the first wedge summand and constant at the basepoint on the second.

Write A=H*(X;k), V=H̃*(X;k) and let ε:A→k be the augmentation. Cellular cohomology gives A=k⊕V with V two-dimensional in degree 2, one-dimensional in degree 5, and zero otherwise. All products of two positive-degree classes vanish, since no sum of two positive degrees present in V is present in H*(X;k).

For f, H*(X²;k)=A⊗_k A is free as an A-module via the first factor, so its EMSS E₂=Tor_A(A⊗A,k) is concentrated in homological degree zero; hence it collapses at E₂.

For p, wedge cohomology identifies H*(X∨X;k) as the A-module A⊕V, where A acts on the first summand by multiplication and on the second through ε (positive-degree classes pulled back from the first wedge component have zero product with the second). Thus
```
E₂(p) = Tor_A(A⊕V,k) = k ⊕ (V⊗_k Tor_A(k,k)).
```
Here total cohomological degree is internal degree minus homological degree. Since the augmentation ideal V is square-zero, the normalized bar complex computing Tor_A(k,k) has zero differential, and a tensor letter from V of degree d contributes total degree d−1. The dimension in total degree 0 is 1, and in total degree 3 it is 2³=8 (all three letters of degree 2; the degree-5 letter contributes 4). Therefore the sum of dimensions of all E₂(p) terms of total degree 5 is 2·8+1·1=17.

We now show that actual H⁵ of the homotopy fiber F_p has dimension at most 15.

### Homotopy fiber of the wedge retraction

Realize F_p by pairs (z,γ) with γ a path in X from p(z) to the basepoint *. Let PX denote paths ending at * and ΩX based loops. The two closed wedge summands give a pushout
```
F_p = PX ∪_{ΩX} (X×ΩX),
```
where ΩX⊂PX by paths starting at *, and ΩX→X×ΩX is γ↦(*,γ). (The finite closed covering gives exactly the gluing topology.) The latter map is a cofibration: the inclusion *→X is a CW-pair cofibration/NDR pair, and its product with ΩX is again an NDR pair. Thus PX→F_p is a cofibration by pushout. PX is contractible, so reduced cohomology of F_p equals relative cohomology H*(F_p,PX;k), and the quotient F_p/PX is (X×ΩX)/(*×ΩX). Relative Künneth over the field yields, as graded vector spaces,
```
H̃*(F_p;k) ≅ V ⊗_k H*(ΩX;k).
```
This also expresses the familiar half-smash description of a wedge projection's homotopy fiber; the gluing proof avoids requiring any special model.

### Low-degree homology of ΩX

Because Y is the reduced suspension Σ(S¹∨S¹), Bott–Samelson identifies H_*(ΩY;k) with the tensor algebra k⟨a,b⟩ on the two degree-1 generators, represented by the adjoints of ι₁,ι₂. Its degree 3 dimension is 8. The adjoint of the iterated Whitehead product α corresponds, up to convention sign, to the iterated Samelson bracket, whose Hurewicz image is the graded Pontryagin commutator
```
[a,[a,b]] = [a,ab+ba] = a²b−ba².
```
Since a²b and ba² are distinct basis words, this class is nonzero over every field, including characteristic 2. Attaching the 5-cell kills α in π₄(X), hence kills this nonzero class under H₃(ΩY;k)→H₃(ΩX;k).

Furthermore Y→X is 4-connected: the relative CW complex has no cells below dimension 5, so relative homotopy groups through dimension 4 vanish by relative cellular approximation. Its loop map is therefore 3-connected. A 3-connected map induces a surjection on H₃ with any field coefficients, by the relative Hurewicz theorem or Serre homology spectral sequence for a fibration replacement (the homotopy fiber is 2-connected). Consequently dim H₃(ΩX;k)≤7, so the same bound holds in cohomology over k.

X is simply connected, so ΩX is path-connected and H⁰(ΩX;k)=k. Applying the preceding half-smash calculation now gives
```
dim H⁵(F_p;k) = 2 dim H³(ΩX;k) + dim H⁰(ΩX;k) ≤ 15.
```
In contrast, E₂(p) has total-degree-5 dimension 17. The cohomological Eilenberg–Moore spectral sequence for the map p to the simply connected finite CW base converges to H*(F_p;k); here the bar complex is finite in each total degree (all positive-degree letters have total degree at least 1), so there is no ambiguity from an infinite filtration. If it collapsed at E₂, the sum of dimensions in degree 5 would equal actual dim H⁵(F_p;k). The contradiction proves noncollapse and answers the original question negatively. In particular no extension or ring-structure issue can account for the difference in vector-space dimension.

## Related Work

The classical wedge-projection half-smash fiber description and the same path-space gluing argument are explicit in [Omar Antolín-Camarena's MathOverflow answer (June 2013)](https://mathoverflow.net/questions/134814/what-is-the-homotopy-fiber-of-a-fold-map/134968); that discussion also refers to [Gray (1971)](https://doi.org/10.1016/0040-9383(71)90004-8). The Bott–Samelson tensor-algebra calculation and [Samelson's graded commutator formula](https://doi.org/10.2307/2372549) are standard. Path-loop noncollapse examples are known, e.g. [Buchstaber–Limonchenko (2019)](https://arxiv.org/abs/1912.12705). The contribution here is their application to the specific preservation question, with an explicit finite CW counterexample that works over every field. The related [Al-Raisi dissertation (2014)](https://hdl.handle.net/1802/28864), Chapter 7, studies particular $DJ(K)\to BU(n)$ Chern/Koszul calculations, not unrestricted Question 5. No absolute novelty claim.

## AI Usage

OpenAI Dot developed and wrote the proof.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the source, cohomological degree count, homotopy-fiber calculation, connectivity and Samelson signs over all fields, and relevant prior work. No formal proof-assistant verification is claimed.
