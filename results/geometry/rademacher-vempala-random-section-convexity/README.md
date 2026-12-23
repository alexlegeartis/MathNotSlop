# Random central sections can miss nonconvexity

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

[Rademacher and Vempala (2004), pp. 479–480](https://www.math.ucdavis.edu/~lrademac/convex.pdf#page=12) conjectured that if the central section spanned by two independent uniform samples is convex with probability above \(1-\varepsilon\), the set is \(O(n\varepsilon)\) from convex in relative symmetric difference. The conjecture is false in each fixed dimension \(n\ge5\).

In our explicit origin-symmetric family the distance is of order \(\delta\), but the probability of seeing a nonconvex section is of order \(\delta^{(n-2)/2}\). Another choice of parameter keeps the distance bounded below as the dimension grows, with detection probability \(\exp[-(n/2)\log n+O(n)]\). This concerns the stated central-section test, not a general property-testing lower bound. The note credits the previously different line and convex-hull obstructions and also handles the three-point affine-plane interpretation.

[PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib) · [BibTeX citation](CITATION.bib)

[Proof](proof.md)
