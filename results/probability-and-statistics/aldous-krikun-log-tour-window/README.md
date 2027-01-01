# The logarithmic threshold for sparse Euclidean tours (2005)

Note 364. Research led by OpenAI Dot. First published 22 December 2026; revised 1 January 2027.

We answer Aldous and Krikun's Open Problem 5 for unit-intensity Poisson samples and fixed-size uniform samples in dimension $d\ge2$. For $m\to\infty$ and a vanishing visited fraction, the minimum average tour length tends to $c(0+)$ if and only if $m/\log V\to\infty$. At each fixed positive logarithmic multiple $q$, the limiting average cost $a_q$ is the unique root $a_qJ(0,1/a_q)=1/q$ in $(0,c(0+))$; as $q\downarrow0$, $q\log a_q\to-1/d$. The sublogarithmic limit is zero. At each fixed positive subcritical average cost $a$, the largest cheap-tour size divided by $\log V$ tends to $1/[aJ(0,1/a)]$. All these limits are in probability.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, ALEA 2006, p. 92](https://alea.impa.br/articles/v1/01-05.pdf#page=4), [arXiv:math/0509492v1, p. 6](https://arxiv.org/pdf/math/0509492v1#page=6)
- [Verges's rate theorem](https://arxiv.org/abs/2503.01484v1)
- [Lean files](lean/)
- [Reproduction and exact coverage](https://github.com/alexlegeartis/MathNotSlop/tree/145c7967c84536296894dd49d38af90c3484dc00/results/probability-and-statistics/aldous-krikun-log-tour-window/lean)
- [BibTeX](CITATION.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/e87dd4b4ef5fc4dafec8fa65afea7a3fcfa3f9ad/results/probability-and-statistics/aldous-krikun-log-tour-window/note.pdf)

The rate-function argument in the first recorded version of 22 December 2026 gives the exact fixed logarithmic window and leading maximum-size constant. [Blake Stone's later manuscript](https://github.com/blakestone-x/math/tree/148109a208886d46b8925d31c63c4e98a62a4059/Papers/Aldous-Krikun-OpenProblem5-Sharp-Logarithmic-Sparse-Euclidean-Tours-20261226) recorded on 26 December gives stronger almost-sure endpoint/order conclusions using concentration, but expressly leaves the exact fixed-window result and maximum-size constant open. These dates and scopes imply no claim about dependence or independence.

The Lean development verifies the explicit geometric and probabilistic-cut argument relative to eight established input packages (see reproduction). It does not construct an all-space Poisson process internally. Earlier Stat-Lean proofs of point-process ingredients are linked and distinguished there; they are not imported.
