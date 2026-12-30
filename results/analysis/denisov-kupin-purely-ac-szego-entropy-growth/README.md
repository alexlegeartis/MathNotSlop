# Nearly Square-Root Entropy for an Absolutely Continuous Szegő Measure (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

S. Denisov and S. Kupin, [*On the growth of the polynomial entropy integrals for measures in the Szegő class*](https://doi.org/10.1016/j.aim.2013.03.014), *Advances in Mathematics* 241 (2013), 18–32, ask on [p. 2 of arXiv:1112.5478v1 (2011)](https://arxiv.org/pdf/1112.5478v1#page=2):

> We conjecture that the construction from theorem 1.1 can be adjusted to produce an a.c. measure $\sigma$.

Their theorem attains the sharp subsequential entropy rate for a single measure in the Szegő class, possibly with a singular part. Remark 2.4 already gives sharp finite-degree suprema over absolutely continuous measures. The conjecture requires one purely absolutely continuous measure attaining the rate infinitely often.

## Result and scope

For every positive $h(N)\to0$, there is one conjugation-symmetric, purely absolutely continuous probability measure $w\,dm$ on the unit circle, with $w>0$ almost everywhere and $\log w\in L^1(m)$, whose orthonormal polynomials satisfy

$$
\int_{\mathbb T}|\varphi_{N_k}|^2\log|\varphi_{N_k}|\,w\,dm
\ge h(N_k)\sqrt{N_k}
$$

at infinitely many even degrees $N_k=2n_k$. The pushforward under $x=\cos\theta$ satisfies the analogous lower bound at $n_k$. The density may be arbitrarily close to 1 in $L^1(m)$ with arbitrarily small logarithmic deficit.

The key additional estimate controls the total-variation distance of the Bernstein–Szegő approximants to the previous density, uniformly in the approximation degree. This preserves the finite entropy witnesses under summable changes and yields an absolutely continuous limit. The earlier finite entropy construction and fixed-degree suprema are credited to Denisov and Kupin.

As a linked consequence, the corresponding positive interval Szegő weight refutes the proposed characterization by the mutual-energy expansion in [the 2006 addendum to Question 5.5, p. 516](https://emis.de/ft/18860#page=6), contributed by Martínez-Finkelshtein. No assertion is made about the other clauses of Question 5.5. The known entropy convergence under the stronger $A_2$ assumption is credited to [Alexis, Aptekarev and Denisov (2022), Corollary 1.4](https://arxiv.org/pdf/1912.09377v2#page=3).

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the mathematical arguments, the relevant prior work and the stated scope.
