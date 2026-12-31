# Prescribed areas of inscribed rectangles (2023)

**Status:** Proof. **Original:** Goenka–Moore–Sun–White 2023, conjecture following Lemma 3.5.

Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

[Goenka, Moore, Sun and White (2023), p. 13](https://arxiv.org/pdf/2309.12597v1#page=13) conjectured that every planar convex body has a boundary-inscribed rectangle of any prescribed positive area up to half its own. We prove this with a logarithmic potential of the covariogram. The fraction $1/2$ is sharp. The classical maximum-area bound goes back to [Radziszewski (1952), Theorem I](https://dlibra.umcs.lublin.pl/Content/30595/PDF/czas4050_6_1952_1.pdf#page=7); the prescribed-area theorem must realize *every* positive area in the stated interval with all four vertices on the boundary. The same result gives folding symmetry at least $4/9$ using the original authors' cap estimate and folding argument. No optimal folding value or above-half classification is claimed.

[Proof](proof.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The revised covariogram proof, sharpness and folding corollary are formalized in Lean, checked conditional on exactly two established theorem inputs: planar Brunn–Minkowski and Goenka et al.'s Lemma 3.6. Both applications are verified, without any further mathematical premises. See [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/6a3123f1a185f890894bbf5119b2f932622c0e7a/results/geometry/goenka-etal-inscribed-rectangles-prescribed-area/lean) for precise statements, external references, and earlier formalized ingredients.

## AI Usage

OpenAI Dot developed the original rotating-strip argument and the revised covariogram proof, and formalized the latter together with the sharpness and folding arguments.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all sixteen formal modules; an independent replay checked the formal development and its two external inputs. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/goenka-etal-inscribed-rectangles-prescribed-area/note.pdf).
