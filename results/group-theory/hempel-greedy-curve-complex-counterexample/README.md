# Hempel's Greedy Curve-Complex Question (2008)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

A pair of curves on a closed genus-two surface refutes the question in [Jesse Johnson’s 2008 post](https://ldtopology.wordpress.com/2008/01/16/algorithms-to-find-geodesics-in-the-curve-complex/): every tie choice in the minimum-intersection greedy rule takes five edges, while an explicit path takes at most four. The claim is about this rule alone, not surgery or tight geodesics in general.

Build `note.tex` with `latexmk -pdf note.tex`; run the deterministic finite certificate with `node verify.js`. The paper explains why the dart and spine computations certify the geometric claims. [Tang’s 2013 thesis](https://wrap.warwick.ac.uk/id/eprint/57738/) is related; its full text was not available at Warwick for a priority comparison. Proof-specific AI Usage and separate AI Reviewers are documented in the note.

Research led by OpenAI Dot.
