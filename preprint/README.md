# SLOP mathematical appendix

This builds a technical preview of the appendix. The default preview has a title page. An optional local article can take its place. Scientific review, final selection and submission remain separate work. The generator does not publish the book, update the website or rebuild individual PDFs.

## Build

Use a clean checkout of a published main commit with full first-parent history and the historical objects listed in `edition.json`. Run from the repository root with Python 3.10+, PyMuPDF 1.26, TeX Live (pdfLaTeX, BibTeX, kpsewhich, standard AMS packages, LaTeX extra, recommended fonts, TikZ and Latin Modern) and Pandoc available.

```sh
python3 -m pip install 'PyMuPDF>=1.26,<1.27'
python3 -m unittest discover -s preprint
python3 preprint/build.py --sample
python3 preprint/build.py
```

The sample selects 50 notes from all areas, including the historical Skolem draft, multipart proofs, graphics, tables and several bibliography styles. For the full run, look in `preprint/out/full/`.

* `SLOP.pdf` is the reading copy.
* `SLOP-arxiv.tar.gz` contains the main TeX file, layout, front matter, navigation, one TeX file per subject and the figures. BibTeX output is embedded in the subject files. This is a candidate source bundle for local testing.
* `SLOP-validation.json` records the snapshot, source paths, individual historical overrides, page ranges, BibTeX warnings and checks. The sample writes parallel files to `preprint/out/sample/`.

To test portability, unpack the source archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error main.tex` there until references stabilize. No Python, Git, BibTeX or network access is needed for this step. Successful local compilation does not establish that arXiv can process or accept the volume.

## Draft with an article

Run `python3 preprint/build.py --article /path/to/article.tex` to produce the draft in `preprint/out/draft/`. Use a trusted, self-contained TeX fragment without a preamble. Start the article with the `start` anchor and top-level SLOP bookmark from `sections/front.tex`, and finish with `\clearpage`. The book supplies `\BookSnapshot`, `\BookCount` and `\BookDate`. Link to notes with `\hyperlink{note.110}{Note~110}`. The article is copied into the draft source archive as `front.tex`. Keep unpublished writing outside the repository. The sample and default preview do not include it.

## Source selection

The catalogue headings give the subject order. Within each heading, numbered research packages follow the permanent registry. The main PDF selection mirrors the site (through156.pdf, then note.pdf, then the first listed PDF) and selects its matching TeX source. External preprints outside the catalogue of packages have no note numbers and are excluded.

The exception in `edition.json` pins Note 110 to the first published draft, before later joint revisions and Lean work. The editorial qualification is separate from the historical text. A future release must distinguish this historical inclusion from the current online paper. This build does not set an arXiv ID or mark any note as included on the site.

Note 240 uses its reviewed assembly script and Pandoc in a temporary copy. Local graphics are bundled, and relative links to proof files are resolved against the recorded Git commit. Note-level declarations, references and bibliography keys are isolated while printed theorem and equation numbers remain local. Macro extraction supports the current collection's conventions. Inspect new packages or unusual TeX constructs before including them. Build only from trusted sources.

The validator checks the final LaTeX log, note starts, subject and note bookmarks, title URLs, index entries and their destinations, internal links, running heads, folios and footer clearance. It does not retrieve every external URL, verify mathematical content or audit attribution. Review bibliography warnings and visually check the generated pages before release.
