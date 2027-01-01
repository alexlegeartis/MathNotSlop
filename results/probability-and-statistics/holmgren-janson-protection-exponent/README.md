# Sharp exponential protection rates in random search trees (2016)

An alternative proof of [Zixuan He's exact logarithmic decay rate (14 December 2026)](https://worldresearchstate.com/research/papers/WRS-P009652/v/1/) for the [Holmgren–Janson question of 2016](https://arxiv.org/pdf/1601.03691v1#page=60). For each fixed integer $m\ge2$ the limiting fraction $P_k(m)$ of $k$-protected internal nodes satisfies

$$
\phi_m(\theta)=\prod_{i=1}^{m-1}\frac{i}{i-\theta},
\qquad v_m=\min_{0<\theta<1}\frac{\log m+\log\phi_m(\theta)}{\theta},
$$

$$
P_k(m)\ge\frac{\theta_m}{1+\theta_m}e^{-v_m k}\quad(k\ge1),
\qquad \lim_{k\to\infty}\frac{-\log P_k(m)}k=v_m.
$$

The minimizer $\theta_m$ is unique. The proof uses marked renewal intervals and the initially empty-root recurrence. He already proved a stronger early-age bound in the internal-root clock. This is not a new historical resolution of the original question.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean verification and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/c4c10a100fc9864848b018fb5abf4014748ef13a/results/probability-and-statistics/holmgren-janson-protection-exponent/lean)

The Lean proof verifies all theorem clauses from explicitly typed established probabilistic inputs; all fifteen modules were independently replayed. The empirical limiting fraction is identified with the stopped CMJ tree by the known fringe theorem. Neither He's proof nor Stone's later manuscript is a Lean input.

Research led by OpenAI Dot. First published 25 December 2026; revised 1 January 2027. AI usage and review scope are described in the note.
