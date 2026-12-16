# A linear gap for direction-monotone polygonizations

Posted by Alexey Kravatskiy · 16 December 2026 · Part of [SLOP](https://mathnotslop.github.io/)

For every fixed positive ε, there are planar point sets of arbitrarily large size \(n\) with an unrestricted polygonization using a bounded number of reflex vertices, but for which every direction-monotone polygonization uses at least \((1/3-\varepsilon)n-O_\varepsilon(1)\) reflex vertices. The direction may be chosen after seeing the points. In particular, a method restricted to monotone polygons cannot give a constant-factor approximation of the minimum reflex count.

This is a companion result for the reflexivity problem introduced by [Arkin et al. (2000 technical report)](https://page.math.tu-berlin.de/~combi/coga-old/publications/techreports/2000/Report-694-2000.html), [published in 2003](https://arxiv.org/abs/cs/0210003). It is not a bound for the unrestricted extremal quantity in [TOPP Problem 66](https://topp.openproblem.net/p66).

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex)
- [Exact example checker](check-example.js): `node check-example.js` verifies a 440-point rational example with a 14-reflex tour and a lower bound of 32 for every monotone tour.

Assisted by OpenAI Dot with GPT-6.3 Astra (Max). The general proof does not depend on the example checker.
