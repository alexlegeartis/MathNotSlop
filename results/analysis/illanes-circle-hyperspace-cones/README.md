# A cone model and optimal embeddings for the finite-fold hyperspaces of the circle (2007)
Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

**Result.** For every n ≥ 1, the hyperspace of nonempty closed subsets of the circle with at most n components is the cone over pairs (V,α) of at most n marked circle points and a probability supported on V, allowing marks of zero mass. This cone embeds in ℝ²ⁿ. Restriction gives the matching embedding of the interval hyperspace. Dimension excludes smaller targets. Together with Martínez-de-la-Vega (2006), the cone result completes the classification of nondegenerate finite graphs with conical n-fold hyperspace.

**Sources and scope.** Illanes, [Hyperspaces of continua](https://doi.org/10.1016/B978-044452208-5/50032-6), 2007, Problem 5; [Models of hyperspaces](https://topology.nipissingu.ca/tp/reprints/v41/tp41004s.pdf#page=13), 2013, Problems 10.1 and 11.1(a–c), p. 51. The cone-at-all-orders question is explicitly repeated in [the author's 2018 workshop slides](https://topology.nipissingu.ca/workshop2018/slides/hiperspacescones.pdf#page=39). The 2004 result on the cone over a solid torus is for n=2; the 2024 paper with Martínez-de-la-Vega treats a two-fold quotient. These are hyperspaces of up to n **components**, not finite subsets of up to n points. We give one common model and one embedding, not four independent discoveries.

**Method.** Collapse each occupied arc, record its normalized length, and recover the marks’ phase using a normalized lift. A kernel potential on the probability simplex gives a uniform radial coordinate including collisions. A nearest-mark measure and a trigonometric moment curve embed the base in a convex boundary.

**AI Usage.** OpenAI Dot's topology research agent developed and wrote the marked-length, convex-radial and moment construction. **AI Reviewers.** A separate Dot agent checked the circle normalization, inverse, zero weights, properness, and the Euclidean embedding. No human or Lean verification is claimed.

[Paper](note.pdf) · [LaTeX source](note.tex) · [Bibliography](refs.bib) · [Citation](CITATION.bib)

