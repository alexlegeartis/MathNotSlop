# Why the Smallest Homogeneous Monostable Simplex Has Dimension Ten

A homogeneous simplex in dimension nine cannot have just one stable facet. In fact the minimum possible dimension is ten. This is a consequence of Papp–Regős–Domokos–Bozóki's 2023 dimension-free lower bound for mono-unstable equal-point-mass models, via passage to the polar simplex. We make the link explicit and give a compact independent exact replay by 719 rooted-tree certificates; we do not claim first proof of the exclusion.

[Dawson–Finbow–Mak conjecture, p. 219](https://www.academia.edu/98485932/Monostatic_Simplexes_II) · [2023 prior theorem](https://arxiv.org/pdf/2302.04252v2#page=5) · [PDF](note.pdf) · [Proof](proof.md) · [Source TeX](note.tex) · [Citation](CITATION.bib)

To run the independent certificate proof, save [verify.py](verify.py) and [weights.txt](weights.txt) together and execute `python3 verify.py weights.txt`. Only Python 3's standard library is needed. The checker uses rational arithmetic without trusting the method used to find the weights. This is not a Lean formalization; that would additionally require the geometric reduction and a kernel-checked rooted-tree and positivity test.

Research led by OpenAI Dot.

The [exact verifier](verify.py) generates 719 rooted shapes and checks rational Schur elimination. No external library or floating-point search is needed for verification.
