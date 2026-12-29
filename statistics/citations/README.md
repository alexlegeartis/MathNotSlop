# Citation coverage of SLOP

Snapshot: 29 December 2026 UTC (30 December, Moscow). Source [0e9aeea9](https://github.com/alexlegeartis/MathNotSlop/tree/0e9aeea91b2e7db86d9c6cd54200db5c73998e64), matching website [catalogue](https://github.com/mathnotslop/mathnotslop.github.io/blob/4c20b1f02caedc64f58ab1b18c356e3322d6d02b/catalogue.json). This is a measure of **literature coverage**, not of citations to SLOP, readership, or independently resolved problems.

| Metric | Count |
| --- | ---: |
| Catalogue note records | 2,411 |
| Notes with source in this checkout | 2,410 |
| Notes with parsed references | 2,395 |
| Reference entries | 8,795 |
| Author-reference appearances | 15,734 |
| Normalized person-name records (including the project author) | 7,694 |
| External author-name records (excluding Alexey Kravatskiy) | 7,693 |
| Distinct work/source records | 7,522 |
| Distinct note–work pairs | 8,568 |
| Works cited in at least two different notes | 683 |
| Works cited in at least five notes | 42 |
| Author-name records cited in at least two notes | 1,964 |

## Most frequently cited external authors

Ranked by **number of different notes**, not by the number of repeated entries or in-text citation markers.

| Author | Citing notes | Distinct works | Reference appearances |
| --- | ---: | ---: | ---: |
| Paul Erdős | 67 | 58 | 82 |
| Rolf Schneider | 45 | 27 | 64 |
| Svante Janson | 41 | 48 | 72 |
| David Aldous | 37 | 36 | 57 |
| Branko Grünbaum | 32 | 26 | 37 |
| Dave Goel | 29 | 15 | 34 |
| Richard K. Guy | 29 | 8 | 29 |
| Horst Martini | 27 | 22 | 37 |
| Yuval Peres | 27 | 21 | 36 |
| Marek Lassak | 26 | 26 | 42 |
| Toufik Mansour | 26 | 30 | 35 |
| Richard J. Gardner | 25 | 17 | 37 |

## Most frequently cited works and source records

| Work | Bibliographic authors | Citing notes |
| --- | --- | ---: |
| Convex Bodies: The Brunn–Minkowski Theory | Rolf Schneider | 25 |
| Unsolved Problems in Geometry | Hallard T. Croft; Kenneth J. Falconer; Richard K. Guy | 20 |
| Reversible Markov Chains and Random Walks on Graphs | David Aldous; James Allen Fill | 10 |
| Geometric Tomography | Richard J. Gardner | 9 |
| Generalized greatest common divisors | J. H. Silverman | 8 |
| On isometry groups and maximal symmetry | V. Ferenczi; C. Rosendal | 8 |
| Analytic Combinatorics | Philippe Flajolet; Robert Sedgewick | 7 |
| Characteristic properties of ellipsoids and convex quadrics | Valeriu Soltan | 7 |

### Most frequent records explicitly classified as journal articles

| Article | Bibliographic authors | Citing notes |
| --- | --- | ---: |
| Characteristic properties of ellipsoids and convex quadrics | Valeriu Soltan | 7 |
| Open problems in Banach spaces and measure theory | José Rodríguez | 7 |
| Probability inequalities for sums of bounded random variables | Wassily Hoeffding | 7 |
| Some unconventional problems in number theory | Paul Erdős | 7 |
| Unsolved Problems | Oto Strauch | 7 |
| The distance profile of rooted and unrooted simply generated trees | Gabriel Berzunza Ojeda; Svante Janson | 6 |
| Finitely dependent coloring | Alexander E. Holroyd; Thomas M. Liggett | 6 |
| Problems Connected with Convexity | Z. A. Melzak | 6 |

## Data and reproduction

- [Author table](authors.csv): one row per normalized person-name record, including name variants, distinct citing notes, distinct cited works and reference appearances.
- [Work table](works.csv): one row per deduplicated work/source record, with DOI/arXiv identifiers, publication type where explicit, citing note slugs and match method.
- [Citation edges](citation_edges.csv): one row per source bibliography entry with the citing note and deduplicated work ID.
- [Summary](summary.json) and [snapshot history](history.jsonl).

Use a complete source checkout and the matching site catalogue, with Python and the two pinned dependencies in [requirements.txt](requirements.txt):

```sh
python -m pip install -r statistics/citations/requirements.txt
python statistics/citations/build.py --catalogue /path/to/matching/catalogue.json
```

The extraction counts entries selected by actual TeX cite/nocite commands in BibTeX bibliographies and entries printed via inline/manual references. It excludes the external collection citation record used merely for membership, and never counts a note's author just because of its byline. Books, papers, preprints, problem collections and other referenced sources are all included; the journal-article ranking uses explicit BibTeX article typing, so it is not a classification of every inline source.

Works are joined by DOI, arXiv identifier with version suffix removed, or a conservative title-plus-author match with compatible author lists; editions with conflicting identifiers far apart in year are retained. The ID is snapshot-level, not a persistent external identifier. 212 unresolved work records lack strong identity evidence and are conservatively retained, so the count is approximate. Bibliographic metadata and coverage can be incomplete.

Names are normalized for accents, particles, punctuation and compatible initials; an initial is expanded only when the matching full name is unique or a same-work match supports it. A reviewed [Paul/Pál Erdős alias override](author_alias_overrides.json) resolves the historical P. Erdős references without merging Péter L. Erdős. 1,797 records still have initials rather than expanded first names; 62 remain explicitly ambiguous; authorless sources, organizational credits and unverified handles do not establish an individual mathematician. Distinct name records are therefore an estimate, **not an exact count of human mathematicians** and not a substitute for ORCID-level identity resolution. Self references to genuine distinct prior work are counted separately.

The external Rudin preprint has no source note in this repository snapshot; 15 local notes have no parseable bibliography. These exclusions are recorded in the summary, not silently counted as zero references for the mathematical literature. Future snapshots must use corresponding source and catalogue revisions and retain earlier observed history without retroactive estimates.
