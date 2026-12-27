# Empty convex hexagons in 3-convex point sets (2010)

The least size forcing an empty convex hexagon in a planar point set in general position with at most three points inside each spanned triangle is $N(3,6)=19$. This determines the lower-bound parameter from [Bhattacharya and Das, §5.4](https://arxiv.org/pdf/1011.0517v1#page=13), not the unrestricted empty-hexagon threshold.

- [Article PDF](note.pdf) · [LaTeX](note.tex) · [Markdown proof](solution.md)
- [Exact verifier](verify.py) · [Replay instructions](../bhattacharya-das-empty-hexagon-or-pseudoheptagon-20/#replay) · [Verification transcript](replay.log)

Run `./replay.sh /path/to/picosat-965 /path/to/drat-trim` to regenerate and check the RUP proof. It has 54,157 clause lines including the empty clause; the generated DIMACS and ASCII proof are pinned by SHA-256 in the script.

Posted by Alexey Kravatskiy for [SLOP](https://github.com/alexlegeartis/MathNotSlop). OpenAI Dot with GPT-6.3 Astra (Max) assisted with the mathematical reduction and exact checks.

Assisted by OpenAI Dot.

[Supplementary reproducibility details](reproduction.md).
