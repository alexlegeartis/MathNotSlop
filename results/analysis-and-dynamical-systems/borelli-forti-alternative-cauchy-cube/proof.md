# The alternative Cauchy equation on cube vertices (Borelli-Forti and Forti, 1994)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Borelli-Forti and Forti (1994), §5 p. 43](https://ndl.ethernet.edu.et/bitstream/123456789/23898/1/John%20M.%20Rassias.pdf#page=56) ask whether their elementary abelian 2-quotient construction describes all normalized solutions of

\[
f(xy)-f(x)-f(y)\in V_n=\{0,1\}^n\setminus\{(1,\ldots,1)\},\qquad f(e)=0,
\]

for n≥4 on stable groups. Stability means that bounded additive defects give additive approximations with bounded error. The [2026 survey](https://doi.org/10.2478/amsil-2026-0008), after Theorem 2.20, still states the higher-dimensional question.

## Theorem

Every normalized solution on a stable group is uniquely f=h−g with additive h and bounded g. Choose characters χ_i:G→R/Z and partitions of K_i=ker χ_i into two subsemigroups D_i,A_i with e∈D_i, A_i possibly empty. Define g_i=0 on D_i, =1 on A_i, and the fractional representative of χ_i in (0,1) outside its kernel. Then the only additional constraint is

\[
G=\bigcup_{i=1}^n H_i,\qquad H_i=D_i\cap D_i^{-1}.
\]

Conversely these data parametrize all bounded normalized solutions on any group, and adding an additive h gives all normalized solutions on stable groups.

## Proof

Stability gives h and bounded g; uniqueness follows because a bounded additive function vanishes by taking powers. The scalar carries δ_i(x,y)=g_i(x)+g_i(y)−g_i(xy) lie in {0,1}. Telescoping powers gives

\[
g_i(x^m)=mg_i(x)-\sum_{k=1}^{m-1}\delta_i(x^k,x).
\]

Dividing by m and using boundedness gives 0≤g_i(x)≤1. Reduction modulo 1 defines a character χ_i. Outside its kernel the representative is unique. On its kernel, zeros and ones form two subsemigroups since 0+0 cannot yield 1, and 1+1 cannot yield 0. Conversely these closures exclude the only two disallowed integral carries −1 and 2. This scalar classification is classical (Forti 1982; survey Theorem 2.4).

Now H_i={x:g_i(x)=g_i(x⁻¹)=0} is a subgroup. For the inverse pair (x,x⁻¹) at least one coordinate carry is zero, so x belongs to some H_i. Conversely if x∈H_i, nonnegative carries give g_i(xy)≤g_i(y); applying x⁻¹ yields equality. Thus δ_i(x,y)=0 for all y and the vector cannot be all ones.

## Counterexample and sharp dimension criterion

In a torsion group each A_i is empty (a positive power would be e). Let G=F₃². The four characters u/3, v/3, (u+v)/3, (u−v)/3 modulo 1 have the four lines as kernels. They cover G and each coordinate is nonzero somewhere, taking values 1/3 and 2/3. G has no nontrivial elementary abelian 2-quotient, so the proposed family is not exhaustive. Finite groups are stable by the same telescoping bound on a finite cyclic subgroup.

A bounded normalized solution with no zero coordinate function exists exactly when G has a quotient C_p² for a prime p≤n−1. For necessity all H_i are proper; choose an irredundant subcover. [Neumann (1954)](https://doi.org/10.1112/jlms/s1-29.2.236) gives finite index of its members. Every k∈K_i has a positive power in H_i by repetition of cosets of powers, so k cannot lie in A_i. Hence H_i=K_i is normal and finite-index. Taking the image in the product of its finite cyclic quotients gives a finite abelian Q covered by at most n proper subgroups.

Enlarge these to maximal subgroups. Each maximal subgroup in a finite abelian group is defined by a hyperplane modulo the relevant primary prime. Fix generator coordinates in all cyclic primary components; they avoid every maximal subgroup from those components. A purely cyclic Q cannot be covered. Let p be the smallest prime of a noncyclic primary component. In the slice with cyclic components fixed and all noncyclic components free, the surviving maximal subgroups cover at most 1/p each and have a common point (free components zero). Fewer than p cannot cover; p cannot cover because equality in the union bound requires disjointness. Thus n≥p+1; the noncyclic primary component gives a C_p² quotient. Conversely p+1 character kernels (the lines) cover C_p²; pull back and repeat characters if additional coordinates are needed.

## Mixed-ray companion

The same chapter p. 41 and the 2026 survey after Theorems 2.18–2.19 ask about mixed-ray solutions. Let

\[
U_2=\{0,e_1,e_2,e_1+e_2,e_1+e_3,e_2+e_3\},\quad
U_3=U_2\setminus\{e_2+e_3\},\quad
U_4=U_2\setminus\{e_1+e_2\}.
\]

The known three-coordinate classification (Forti 2026 Theorem 2.20) says that an all-active bounded normalized V₃ solution factors through a Klein four quotient, with two values −1/2 and one zero on each nonzero coset. It realizes all V₃ vertices as defects (same nonzero coset pairs give doubletons, distinct nonzero cosets give singletons). Hence every proper U_i solution has a zero coordinate function.

When g₂=0 the allowed carries imply δ₁≥δ₃ (no singleton e₃). Then q=g₁−g₃ is a bounded normalized scalar solution with carries δ₁−δ₃ in {0,1}. By the powers argument q≥0 and its carries together with those of g₃ sum to at most one. The two corresponding zero-inverse subgroups cover G, and a group is not the union of two proper subgroups: multiplying elements in the two set differences gives an element outside both. Thus q=0 or g₃=0, excluding coexistence of nonzero values on e₁ and e₁+e₃ rays. For g₁=0 the corresponding argument applies, and U₃ additionally forbids e₂+e₃ so g₃=0.

For arbitrary bounded normalized scalar solutions r,s of defect {0,1}, the complete bounded vector lists are U₂: (r,s,0), (r,0,r), (0,s,s); U₃: (r,s,0), (r,0,r); U₄: (r,0,0), (0,s,0), (r,0,r), (0,s,s). For U₄ when g₃=0, forbidding e₁+e₂ forces one coordinate to vanish by the two-subgroup argument; if one of the first two is zero, carry dominance applies. Every displayed form has permitted defects.

## Related work and scope

The scalar lift classification, stable-group reduction, three-coordinate classification, and finite-cover theorem are prior. The new result is the vector coupling criterion, classification, elementary-2 counterexample, and mixed-ray exclusion. No claim for f(e)≠0 or absolute priority across all subsequent literature.

## AI Usage

OpenAI Dot developed the subgroup-cover characterization, finite-field example, dimension criterion and carry-dominance proof, and screened primary and later sources.

## AI Reviewers

Separate OpenAI Dot review checked the exact historical question, the 2026 survey, both directions of the classification and cover and mixed-ray arguments. No human or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
