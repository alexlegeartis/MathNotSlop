# The sharp perimeter of a largest-area triangle in a normed plane (2010)

[Lassak 2010 p. 82](https://publi.math.unideb.hu/paper/1476/download/10_5486_PMD_2010_4581.pdf#page=4). See [typeset proof](note.pdf).

## Exact planar proof

Let Δ=conv{v_0,v_1,v_2} be any maximum-area triangle in the unit ball B, and order vertices counterclockwise. Its area A>0. Write e_i=v_{i+1}−v_i with indices modulo 3 and ℓ_i=||e_i||>0. Since Σe_i=0, det(e_0,e_1)=det(e_1,e_2)=det(e_2,e_0)=2A. All three points w_i=e_i/ℓ_i belong to B. The triangle W they form has
area(W)=1/2 Σ_i det(w_i,w_{i+1})
=A(1/(ℓ_0ℓ_1)+1/(ℓ_1ℓ_2)+1/(ℓ_2ℓ_0)).
This is positive. Maximality gives S/(ℓ_0ℓ_1ℓ_2)≤1 for S=Σℓ_i. AM–GM gives ℓ_0ℓ_1ℓ_2≤(S/3)^3, hence S≤(S/3)^3 and S≥3 sqrt(3). Every largest-area triangle in the Euclidean unit disk is equilateral with side sqrt(3) (classical by angle concavity or area decomposition), so constant is sharp, as already observed by Lassak. If equality holds then all three ℓ_i=sqrt(3), and W is also largest-area; conversely a largest-area triangle with these exact lengths is equality. No uniqueness/classification of the host unit disk claimed.

This proves the exact full conjecture for all normed planes and every largest-area triangle. Asymmetric gauge extension: each e_i divided by its oriented gauge again belongs to unit ball, determinant argument unchanged; apply either cyclic orientation.

## Companion: n-dimensional edge product and perimeter

Let v_0,...,v_n maximize n-volume V>0 in B⊂R^n. Any cyclic ordering gives e_i=v_{i+1}−v_i, i mod n+1, gauge lengths ℓ_i>0. The n first edges form a basis, with determinant absolute n!V by triangular change from vectors v_i−v_0. All n-column minors of E=(e_0,...,e_n), after cofactor signs, are equal since E has rank n and kernel spanned by (1,...,1). With w_i=e_i/ℓ_i∈B, expand the homogeneous-coordinate determinant of (w_i,1) by last row. All terms have common sign and original minor magnitude n!V. Therefore
V(conv{w_0,...,w_n})/V = Σ_{i=0}^n Π_{j≠i}1/ℓ_j = S/(Π_i ℓ_i) ≤1.
Consequently by AM–GM S≤(S/(n+1))^{n+1}, so every Hamiltonian cycle through the vertices has total gauge length at least (n+1)^{1+1/n}. Equality requires equal cycle edge lengths (n+1)^{1/n} and the normalized edge simplex to be largest.

In a genuine norm, lengths undirected. Uniformly averaging over all cycles, every edge of the complete graph is included with probability 2/n. Thus the sum of ALL n(n+1)/2 edge lengths is at least n/2 * (n+1)^{1+1/n}. This strictly improves Lassak's 2010 Remark3 bound (n+1)^2/2 because (n+1)^{1/n}>1+1/n for n≥2: (1+1/n)^n<e<3≤n+1. No optimality claim in n>2 and no assertion for a noncycle selection of n+1 edges.
