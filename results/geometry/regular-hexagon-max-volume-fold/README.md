# The Maximum Volume Folded from a Regular Hexagon (2007)

Among all Alexandrov perimeter gluings of the unit-area regular hexagon, the unique optimum up to source symmetries is the tetrahedron obtained by identifying three consecutive corners and reflecting each intervening arc about its midpoint. The maximum is \(1/(18\,3^{1/4})\), about 0.04221309, below the square's maximum.

This settles the regular-hexagon case of the Akiyama–Nakamura comparison reported by [Kano, Ruiz, and Urrutia (2007), §3.3](https://doi.org/10.1007/s00373-007-0720-5). This case is used in [the full regular-polygon theorem](../akiyama-nakamura-volume-conjecture/).

- [Proof (PDF)](note.pdf)
- [Proof (Markdown)](solution.md)
- [Exact checker](verify_hexagon_optimum.py) and [certificate](optimum-manifest.txt.gz)

Replay with Python 3, assertions enabled:

```sh
gzip -dc optimum-manifest.txt.gz > optimum-manifest.txt
python3 verify_hexagon_optimum.py optimum-manifest.txt
```

All 486 contiguous parameter cells are checked using exact arithmetic. The checker also verifies the nonpath tetrahedron and rectangle computations. SciPy is not needed to replay the certificate.

SHA-256: checker `95a75dc2dc2eb84fd7cbf38e8f1bd2c6e7d8fb5d6a6ad2c96124140e074358d8`; plain certificate `7a185ad8364d29d9c688847dd53e9d3491aeb038cf7926d314990161418a324c`.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

[Supplementary reproducibility details](reproduction.md).
