# Proof of Strasser's Example 6.6 (1982)

[Primary paper, p. 246](https://link.springer.com/content/pdf/10.1007/BF00531826.pdf#page=24). Let F(t)=exp(√a B_H(t)−a|t|^(2H)/2), positive continuous integrable almost surely, and k=M−W a bounded nonnegative kernel tending to zero at infinity and positive on an interval. The continuous convolution J(x)=∫k(x−t)F(t)dt attains a positive maximum.

For each rational interval I contained in positive frequencies, the harmonizable fBm representation supplies an independent standard Gaussian regression coordinate Z with bounded tilt h(t) proportional to ∫_I sin(tu)du or ∫_I(cos(tu)−1)du. Write X=R+hZ with R independent. Conditional on R, the supremum over x of ∫k(x−t)e^{R(t)+zh(t)}dt is finite convex in z. It is differentiable at the independent Gaussian Z almost surely, so all maximizing x have the same derivative in that direction. Taking countably many directions, competing maximizers would yield a signed measure (k(x−t)−k(y−t))F(t)dt of mass zero annihilating the interval averages of all sine/cosine transforms. Continuity and Fourier uniqueness make this measure zero. Since F is positive, x≠y would create an a.e. nonzero period of k, contradicting nonzero k tending to zero at infinity. This gives uniqueness under P0 and every equivalent likelihood measure.

For maximum-probability loss J_b(x)=∫_{x−b}^{x+b}F(t)dt, a maximizer at any fixed x requires a nondegenerate Gaussian increment to vanish, so the unique optimizer distribution is atomless. Source Proposition 1.6, Proposition 1.10 and Corollary 1.11 then provide limit minimaxity and asymptotic minimaxity. The discontinuous interval-loss risks also converge uniformly on compact localized sets by total-variation equicontinuity and the atomless weak limit.

## AI Usage
OpenAI Dot derived the bounded Gaussian regression and Fourier argument.

## AI Reviewers
Independent root review of the original question and the proof; no human peer review or formal verification.
