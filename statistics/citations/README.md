# Citation coverage of SLOP

Snapshot: 30 December 2026 UTC (31 December, Moscow). Source [0c9775cb](https://github.com/alexlegeartis/MathNotSlop/tree/0c9775cbc724d0393822e48d63484d4e50b9a626), matching deployed website [catalogue](https://github.com/mathnotslop/mathnotslop.github.io/blob/a007de5c403d31ad64f82d8626dc01c3d1901ea7/catalogue.json). This is a measure of **literature coverage**, not of citations to SLOP, readership, or independently resolved problems.

| Metric | Count |
| --- | ---: |
| Catalogue note records | 2,571 |
| Notes with source in this checkout | 2,570 |
| Notes with parsed references | 2,555 |
| Reference entries | 10,107 |
| Author-reference appearances | 18,272 |
| Normalized person-name records (including the project author) | 8,780 |
| External author-name records (excluding Alexey Kravatskiy) | 8,779 |
| Distinct work/source records | 8,686 |
| Distinct note–work pairs | 9,837 |
| Works cited in at least two different notes | 766 |
| Works cited in at least five notes | 44 |
| Author-name records cited in at least two notes | 2,242 |

## Most frequently cited external authors

Ranked by **number of different notes**, not by the number of repeated entries or in-text citation markers.

| Author | Citing notes | Distinct works | Reference appearances |
| --- | ---: | ---: | ---: |
| Paul Erdős | 68 | 59 | 83 |
| Rolf Schneider | 47 | 27 | 66 |
| Alexey Kravatskiy | 42 | 39 | 49 |
| Svante Janson | 41 | 48 | 72 |
| David Aldous | 38 | 37 | 58 |
| Branko Grünbaum | 33 | 26 | 38 |
| Dave Goel | 30 | 16 | 35 |
| Richard K. Guy | 29 | 8 | 29 |
| Toufik Mansour | 28 | 34 | 42 |
| Horst Martini | 28 | 23 | 38 |
| Yuval Peres | 28 | 22 | 37 |
| Erik D. Demaine | 27 | 27 | 44 |

## Most frequently cited works and source records

| Work | Bibliographic authors | Citing notes |
| --- | --- | ---: |
| Convex Bodies: The Brunn–Minkowski Theory | Rolf Schneider | 26 |
| Unsolved Problems in Geometry | Hallard T. Croft; Kenneth J. Falconer; Richard K. Guy | 20 |
| Reversible Markov Chains and Random Walks on Graphs | David Aldous; James Allen Fill | 10 |
| Geometric Tomography | Richard J. Gardner | 9 |
| Generalized greatest common divisors | J. H. Silverman | 8 |
| Geometric Folding Algorithms: Linkages, Origami, Polyhedra | Erik D. Demaine; Joseph O'Rourke | 8 |
| On isometry groups and maximal symmetry | V. Ferenczi; C. Rosendal | 8 |
| Analytic Combinatorics | Philippe Flajolet; Robert Sedgewick | 7 |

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

## Cross-section reuse of cited works

Among 766 repeated work records, 86 occur in notes assigned to at least two different catalogue sections. Restricting to explicitly classified journal articles, 47 of 396 repeated article records cross a section boundary. 2553 citing notes were mapped to a section, and 2 were not. This is a lower-bound diagnostic for bibliographic reuse across the seven catalogue sections, not a measure of readership, influence, or interdisciplinarity of the cited work itself.

| Work | Citing notes | Catalogue sections |
| --- | ---: | --- |
| Probability inequalities for sums of bounded random variables | 7 | Analysis and dynamical systems, Combinatorics and graph theory, Number theory, Probability and statistics |
| Drei Sätze über die n-dimensionale euklidische Sphäre | 3 | Analysis and dynamical systems, Convex geometry and geometric probability, Discrete geometry and point configurations |
| Some Open Problems | 3 | Convex geometry and geometric probability, Discrete geometry and point configurations, Probability and statistics |
| Unsolved Problems in Geometry | 20 | Convex geometry and geometric probability, Discrete geometry and point configurations |
| Geometric Folding Algorithms: Linkages, Origami, Polyhedra | 8 | Convex geometry and geometric probability, Discrete geometry and point configurations |

The snapshot matches the deployed #805 corpus. A correction in the next source release separates the 2000 folding technical report from its 2002 journal sequel; that change is deliberately not retroactively included in this deployed-corpus snapshot.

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

Works are joined by DOI, arXiv identifier with version suffix removed, or a conservative title-plus-author match with compatible author lists; editions with conflicting identifiers far apart in year are retained. The ID is snapshot-level, not a persistent external identifier. 219 unresolved work records lack strong identity evidence and are conservatively retained, so the count is approximate. Bibliographic metadata and coverage can be incomplete.

Names are normalized for accents, particles, punctuation and compatible initials; an initial is expanded only when the matching full name is unique or a same-work match supports it. A reviewed [Paul/Pál Erdős alias override](author_alias_overrides.json) resolves the historical P. Erdős references without merging Péter L. Erdős. 1,969 records still have initials rather than expanded first names; 78 remain explicitly ambiguous; authorless sources, organizational credits and unverified handles do not establish an individual mathematician. Distinct name records are therefore an estimate, **not an exact count of human mathematicians** and not a substitute for ORCID-level identity resolution. Self references to genuine distinct prior work are counted separately.

The external Rudin preprint has no source note in this repository snapshot; 15 local notes have no parseable bibliography. These exclusions are recorded in the summary, not silently counted as zero references for the mathematical literature. Future snapshots must use corresponding source and catalogue revisions and retain earlier observed history without retroactive estimates.
