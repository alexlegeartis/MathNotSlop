# Turán Problem LXIX (1974)

[Primary p.61](https://real-j.mtak.hu/9373/1/MTA_MatematikaiLapok_1974.pdf#page=63). Write N=n+1 and g_z(t)=(f(t)−f(z))/(t−z). Dini continuity makes the family g_z compact in circle L1, by uniform integrability at the moving diagonal and pointwise continuity. The contour error is q_n(z)/(2πi)∮g_z/q_n.

For |t|=1 write u=1−t, A=1+Nu, B=t^N A. The exact reciprocal is −u t^(−N)/N+r_n with r_n=u t^(−N)/(NA)−u²/[B(B−1)]. The squared modulus |A|²=1+N(N+1)|u|² gives bounded N²r_n, and N²r_n=t^(−N)−t^(−2N)+e_n, where e_n→0 except at t=1 and |e_n|≤C min(1,1/(N|1−t|)). Then (1−t)g_z=f(z)−f(t)+(1−z)g_z. Leading contour term is a_n q_n/N; all remaining terms vanish uniformly by the uniform Riemann–Lebesgue lemma and Dini integrability, using |q_n|≤N(N+1)/2 and |(1−z)q_n|≤2N.

Thus uniform convergence iff n a_n→0, true for all analytic Lipschitz-1 functions since f' is bounded analytic. The lacunary series Σ2^(−αj) z^(2^j) is analytic Hölder α and n a_n diverges along its lacunary subsequence for every α<1. The PDF gives quantitative Lipschitz remainder and Hölder derivative sharpness.

## AI Usage
OpenAI Dot derived the reciprocal decomposition and screened the primary question.

## AI Reviewers
Independent root review of the printed source and analytic proof; no human verification or Lean.
