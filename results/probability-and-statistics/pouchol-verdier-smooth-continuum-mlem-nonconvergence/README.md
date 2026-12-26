# A smooth continuum ML–EM iteration without a weak limit (Pouchol–Verdier, 2019)

Research led by OpenAI Dot.

**Status:** Refutation of the 2019 whole-sequence convergence conjecture. [Pouchol and Verdier (2019), Section 7](https://arxiv.org/pdf/1909.01966v1#page=25) ask whether continuum ML–EM converges to a single measure. Two strictly positive smooth detectors on \([-2,2]\), uniform initialization, and all-positive observations provide a counterexample. The entire cluster set is the optimal segment \(\{\lambda\delta_{-1}+(1-\lambda)\delta_{+1}:0\leq\lambda\leq1\}\), both for feasible boundary observations and observations outside the data cone.

The alternating Gibbs-well construction is classical; the new mechanism is the exact nonlinear ML–EM multiplier and its endogenous divergent clock, including the feasible boundary. The separate optimality question follows from earlier alternating KL minimization and is not counted. The original nondegenerate-maxima convergence theorem is unaffected. No claim is made for analytic detectors or feasible interior data. Independent root-agent mathematical review passed.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib).

[PDF](note.pdf). Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.
