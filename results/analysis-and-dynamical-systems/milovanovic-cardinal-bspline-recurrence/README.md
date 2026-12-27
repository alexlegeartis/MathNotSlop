# Cardinal B-spline recurrence coefficients (2016)

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

**Status:** Proof. **Significance:** ★★★. Two original conjectures.

Gradimir V. Milovanović's [paper](https://doi.org/10.1007/s11075-016-0256-y), online 2016 and print 2017, Conjectures 1 and 2 (pp. 345, 347), asks for a particular all-index rational factorization and a five-term asymptotic expansion. Both hold. Parity Hankel determinants prove the factorization, and row-normalized Hermite Gram determinants give a convergent, all-orders, fixed-index expansion whose coefficients are polynomials in the recurrence index. A finite exact rational certificate verifies the four correction polynomials after a proved degree bound.

- [Proof](proof.md)
- [Exact rational certificate](verify.py) (Python 3 standard library)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## Citation
```bibtex
@misc{kravatskiy2026slop,
  author = {Kravatskiy, Alexey and Oseledets, Ivan},
  title  = {{SLOP}: {AI}-Led Research on Small and Large Open Problems in Mathematics at Scale},
  year   = {2026},
  howpublished = {\url{https://mathnotslop.github.io/overview/}}
}
```

Run `python3 verify.py` for the four finite trace identities.
