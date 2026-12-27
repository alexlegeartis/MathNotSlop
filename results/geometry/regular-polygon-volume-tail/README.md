# A Volume Bound for Folds of Regular Polygons with at Least Twelve Sides (2007)

Every convex Alexandrov perimeter gluing of a unit-area regular polygon with at least twelve sides has volume less than 0.05573, below the square's maximum. The proof uses barycentric variance on the two caps and a straight-segment sweep of the convex body; it does not require classifying the crease patterns. Together with the comparisons through the octagon, it leaves three side counts: 9, 10, and 11, for the regular-polygon conjecture.

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Rational numerical checker](verify_cap_variance_tail.py)

Replay with Python 3:

    python3 verify_cap_variance_tail.py

This estimate supplies the large-side-count range in [the full regular-polygon theorem](../akiyama-nakamura-volume-conjecture/).

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
