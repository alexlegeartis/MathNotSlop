# Universal Consistency of Two Empirical Moment Generating Function Normality Tests (2016–2017)

The two conjectures concern distinct normality tests introduced in the preprints of [Henze–Jiménez-Gamero (2017), p. 9 after Theorem 4.1](https://arxiv.org/pdf/1711.07199v1#page=9) and [Henze–Jiménez-Gamero–Meintanis (2017), p. 11 after Theorem 6.1](https://arxiv.org/pdf/1706.03029v1#page=11). The former includes the univariate question of [Henze–Koch (2016), §6.3, p. 17](https://arxiv.org/pdf/1612.08586v1#page=17). [Ebner–Henze (2020), §§2.2–2.3](https://arxiv.org/pdf/2004.07332v1#page=7) restate both conjectures.

The first statistic compares the empirical moment generating function of standardized data with that of the standard Gaussian. The second compares the product of the empirical moment generating function and the empirical cosine transform with the constant one. Write their statistics as \(HJ_{n,\gamma}\) and \(HJM_{n,\gamma}\), respectively, for the weight \(e^{-\gamma\|t\|^2}\).

We prove, with no moment assumptions, that for every non-Gaussian sampling law of full affine span and independent identically distributed observations, almost surely,
\[
\begin{aligned}
\liminf_{n\to\infty}HJ_{n,\gamma}/n &>0 &&(\gamma>1),\\
\liminf_{n\to\infty}HJM_{n,\gamma}/n &>0 &&(\gamma>0).
\end{aligned}
\]
The original null-limit regimes \(\gamma>2\) and \(\gamma>1\), respectively, give universal consistency.

The proof derives exponential moment bounds for standardized empirical distributions from each small integral discrepancy. For the product statistic, analyticity of the limiting cosine transform extends local bounds to all transform arguments; the authors' existing Gaussian characterization then applies. Affine convergence of types transfers Gaussianity to the original sampling law.

The original definitions, finite-moment consistency results, Gaussian characterizations and null-limit laws are credited. [Chen–Genton (2022/2023), Table 1](https://marcgenton.github.io/2023.CG.ISR.pdf#page=9) already label these tests universally consistent without an all-alternatives proof; [Madukaife et al. (2023/2024)](https://doi.org/10.22034/jirss.2024.713812) likewise label the first test universally consistent. No first-assertion claim is made. The signed-integral variant, GARCH models and new null calibration are outside the scope.

## AI Usage
OpenAI Dot developed the proofs, searched related literature and prepared this note.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed both exact original questions, the joint mathematical proof and the available related literature. No human or Lean review is claimed.
