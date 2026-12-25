# Weak and strong positive sense for almost-periodic convolutions (Benson, 1959)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

## Original question

[Benson (1959), p. 375](https://msp.org/pjm/1959/9-2/pjm-v9-n2-p03-s.pdf#page=12) asks whether weak positive sense can be replaced by positive sense in Theorem 1. For a real almost-periodic x we form y(t)=−∫₀∞ k(τ)x(t−τ)dτ. Let Γ be the image of (x,y). Positive sense (Definition A) means one lower bound for continuous counterclockwise argument increments on all time intervals about every P outside Γ. Weak positive sense permits the lower bound to depend on P outside the closure (Definition B). Theorem 1 gives weak positive sense for integrable k with k′ a positive Laplace transform, and Theorem 2 gives positive sense for finite negative exponential sums.

## Theorem

There exist an entire real kernel k integrable on the positive half-line, with k′(t)=∫e^{−st}dμ(s) for positive μ, and a single smooth real limit-periodic input x (all derivatives almost periodic) such that Γ is compact and the infimum of argument increments over P outside Γ and all time intervals is minus infinity.

## Finite head

Write ℓ_n(t)=1[t≥0] Σ_{i=1}^n w_i e^{−a_i t}, with strictly increasing positive a_i and positive w_i. For m=⌊(n−1)/2⌋ choose 2m+1 ordered nodes t_j in [1/4,1/2]. A test function b compactly supported in (0,1/4) can realize arbitrary exponential moments I_i=∫e^{a_i s}b(s)ds by linear independence of the n exponentials on an interval. At the nodes ℓ_n*b=Σw_i e^{−a_i t_j}I_i. Prescribe alternating values (−1)^j: supplement to n nodes if necessary, and the exponential evaluation matrix is invertible by the elementary n−1 distinct-zero bound (division by one exponential and Rolle induction).

Inside each interval (t_j,t_{j+1}) add a smooth bump strictly of sign (−1)^j, flat at both endpoints. Their combined supremum norm is below 1/(2‖ℓ_n‖₁). The output signs at nodes are retained, and the curve traverses the open right half-plane from the positive to negative vertical axis, and the left half-plane in the reverse direction, so the argument increment is exactly −2πm. A further smooth correction supported in (1/2,3/4) cancels all first n moments without altering the earlier segment. Call the resulting function b_n and let ρ_n>0 be the minimum norm of (b_n,ℓ_n*b_n) on the selected segment.

## Exact tail annihilation

Fix d_i=2^{−i−4}. After b_n is known, choose ε_n∈(0,1) so both

\[
\|b_n\|_\infty(e^{\varepsilon_n}-1),\qquad
\|b_n\|_\infty[\|\ell_n\|_1(e^{\varepsilon_n}-1)+\varepsilon_n e^{\varepsilon_n}]
\]

are below ρ_n/8. Choose each next a_i sufficiently large and w_i sufficiently small that η_i=e^{−a_i d_i} and w_i/a_i are at most 2^{−i}min(1,ε₁,…,ε_{i−1}), and w_i≤2^{−i}e^{−ia_i}. Then the series k(z)=−Σw_i e^{−a_i z} converges normally on compacta, including its derivative, and is integrable on [0,∞). Its derivative is the Laplace transform of Σ a_i w_i δ_{a_i}. Write ℓ=−k causally.

For each n, take the signed measure

\[
h_n=\mathop{\ast}_{i>n}(\delta_0-\eta_i\delta_{d_i}).
\]

It converges in total variation: product norms bounded by exp(Ση), finite tail products differ from δ₀ by at most exp(tail sum)−1. All supports lie in [0,1/16], and ‖h_n‖≤e^{ε_n}, ‖h_n−δ₀‖≤e^{ε_n}−1. For i>n the moment ∫e^{a_i s}dh_n(s) vanishes by the ith factor, and total-variation convergence on the common compact support preserves this moment.

Set z_n=b_n*h_n. It is smooth supported compactly in (0,1), and factorization gives zero moments at every rate (first n using b_n, later using h_n). Then ℓ*z_n is also compactly supported in (0,1): before the block it is causal zero, afterwards each exponential term is zero by the corresponding moment; exchange is justified by Σw_i/a_i finite. Young's inequality bounds ‖z_n−b_n‖∞ and ‖ℓ*z_n−ℓ_n*b_n‖∞ by the two chosen ε_n expressions. Consequently the corrected curve stays within ρ_n/4 of the finite head on its chosen segment. Straight homotopy avoids zero and the relative endpoint angles differ by less than π/2 each; the increment is at most −2πm+π.

## One limit-periodic input

Periodify each z_n at starts 2^{n−1}+j2^n, j integer. Starts of different layers have different 2-adic valuations, and unit blocks do not overlap. Call the periodification Z_n. Choose positive λ_n with λ_n(1+max_{0≤j≤n}‖z_n^(j)‖∞)≤2^{−n}. Then x=Σλ_n Z_n and each derivative converge uniformly from sums with common period 2^N for the first N layers. Thus x and every derivative are limit-periodic. Convolution exchanges with the uniform sum by integrability and with each periodification by disjoint supports. Since the individual input and output blocks are compactly supported within the same unit interval, the full curve within each n-block is exactly the scaled individual curve λ_n(z_n,ℓ*z_n), with no contributions from other layers.

Γ is the union of zero and these countably many compact scaled block images; their norms shrink to zero, so Γ is compact. It has planar measure zero since each block curve is smooth. Choose any Q_n outside Γ with |Q_n|<λ_n ρ_n/4. The segment relative to Q_n stays within half λ_nρ_n of the original finite-head segment relative to zero. The same homotopy estimates give an argument increment ≤−2π⌊(n−1)/2⌋+2π→−∞. This proves failure of the common bound.

## Related work and scope

[Loewner (1948)](https://doi.org/10.2307/1969280) and Benson's Theorems 1–2 are the direct prior. The constructed kernel satisfies the weak-positive-sense theorem: only its proposed uniform upgrade fails. This is not a classification of all infinite-rate kernels. No absolute priority over all subsequent literature is asserted.

## AI Usage

OpenAI Dot developed the finite-head interpolation, compact moment-annihilation blocks and disjoint periodization, and screened primary and later sources.

## AI Reviewers

Separate OpenAI Dot review checked the source question, recursion, infinite convolution, compact input-output support and argument homotopies. No external or formal verification is claimed.

[PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
