# SLOP research-note style

Use this style for new notes and for a note being revised after formalization. See the [author prompt](templates/prompts/note-author.md), [independent reader prompt](templates/prompts/note-reviewer.md), [review procedure](REVIEW.md) and [worked example, Note 1571](results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids/note.tex). Leave unrelated published sources intact.

## First page

The [shared package](templates/latex/slopnote.sty) prints **Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)** once above the title. Only the series name is linked. The builder supplies a space and **Note** with its permanent number for a listed paper. Never assign a number to a draft. Use a short descriptive title with the year of the original question.

Give the human authors. Attribute the actual role of the tool on a separate line using **Research led by** or **Assisted by**. Add the model and reasoning level if recorded. Give the first publication date. On revision keep that date and add the latest revision date.

For proofs open the short abstract with “We prove …”. State the mathematical claim and its range, name the source authors and year, and disclose a partial result or an open assumption. A complete mathematical answer may have partial Lean coverage.

## From question to proof

Define the object, give the closest previous result and state what the source still asks. Cite the exact page or problem. If the wording matters, quote a short passage verbatim using `slopquestion` and a Markdown block quote. Otherwise use an attributed paraphrase. Explain how the theorem answers the question in this particular case. For example, Note 1571 promises explicit bounds immediately after the central symmetry question. A restricted result should instead signal the restriction here.

Put the proof or its motivating idea immediately after the theorem. In a short note integrate prior work into the opening. A longer comparison can precede the theorem or follow the proof. Compare both claim and mechanism, checking recent work since 2025 and equivalent formulations under [the research instructions](AGENTS.md).

## Mathematical exposition and reproducibility

Read the whole argument in order. Explain why the idea works, what each auxiliary object does, which inequalities dictate the parameters, how each lemma advances the proof and how the last step recovers the claimed scope. Define domains, notation and conventions on first use. Explain a new operator with an example when useful. Number reused estimates. Use as few sections as the argument needs. A reader should be able to reconstruct the decisive steps without code, the chat or an earlier version.

Keep a clear proof. Simplify when a new lemma removes a complication. Replace a construction when it improves the argument, strengthens the result or fixes a defect. Preserve attribution and present one coherent proof. Describe any different formal route in Verification. For computations give the exact reduction, bounds, arithmetic and certificate argument. Put executable instructions, toolchain and diagnostics in the package README. Keep essential problem requirements verbatim where needed. Apply the same scientific standard to `note.tex` and `proof.md`.

## After the proof

Use the following unnumbered headings at the same level, in order. Omit inapplicable sections.

- **Verification** states the exact coverage in prose. For the repository's code use `The \slopformalization{FULL-CODE-SHA}{AREA/SLUG} verifies …` once. This prints plain “Lean formalization” with a footnote linking the Lean directory at the full hash. Only a short address appears in print. State every additional theorem and justify it where used with precise citations. Name any missing step. Keep original hypotheses separate from external inputs. Follow [the two review decisions](REVIEW.md).
- **AI Usage** describes actual contributions. **AI Reviewers** records the scope of a separate review, with known tool details and no implied human review.
- **Revision history** names the change and links the prior PDF using `\slopprevious{FULL-PRIOR-SHA}{AREA/SLUG}{previous version}`. Use the actual prior path. A single revision is dated in the header. For multiple entries, give the newest first and date each at the end. Distinguish a replacement proof from a correction. For a corrected theorem, state the old and new scope beside the theorem too. Preserve access to the original.
- **References** identify the scholarly works used. The note's own code belongs in Verification. The series imprint already establishes membership in SLOP.

## Bibliography content

Use one entry per work. Check authors, title, venue, volume, issue, pages or article number, publication year, status, edition and identifiers against the sources. Put theorem numbers, pinpoint pages and the role of each work in the argument. Never append generic labels such as “Online version”.

**End the publication details with a period.** On the very next line, with no paragraph gap, print clickable DOI and versioned arXiv identifiers in body type. Separate them with `\quad`. No punctuation between the links or after the last one. Print a single identifier alone. When neither exists, link the title to a checked stable source if available. A long identifier requires visual review.

For new or revised notes copy [note-template.tex](templates/latex/note-template.tex) and [refs.bib](templates/latex/refs.bib). With `\bibliographystyle{slopplain}` the repository builder reads a bare `doi`, `archivePrefix = {arXiv}`, a checked `eprint` including its version, and optional fallback `url`. Avoid repeating links in `note` or `howpublished`. The builder generates the BibTeX style privately from the installed plain style. Existing styles retain their behavior. Standalone distributions need the prepared style or a self-contained source.

For a manual bibliography use `slopreferences` like `thebibliography`. The following command supplies the line break and links. Leave an absent argument empty.

```tex
\begin{slopreferences}{9}
\bibitem{ep}
Herbert Edelsbrunner and J{\'a}nos Pach.
Maximum Betti numbers of {\v C}ech complexes.
\emph{Discrete \& Computational Geometry}, 75(2):597--624, 2026.
\slopids{10.1007/s00454-025-00796-5}{2310.14801v1}
\end{slopreferences}
```

## Bibliography capitalization

Protect names, acronyms and case-sensitive mathematics inside BibTeX titles, for example `title = {On {Ptolemy}'s theorem}`. Use double braces for literal full-title capitalization. Inspect the final PDF and fix the source of each title warning.

## No umbrella self-citation in individual notes

Keep the umbrella key `kravatskiy2026slop` out of the research bibliography and proof. Leave external citation records, including `CITATION.bib` and `CITATIONS.bib`, intact. Cite actual separate research results where relevant.

## Readable mathematical layout

Use A4, one-inch margins, slightly open leading, regular 17 pt title and 12 pt body, abstract, headings, quotations and references. Keep a centered abstract heading and inset abstract. The first paragraph after the abstract starts flush with the body margin. The shared style supplies the vertical gap and suppresses only the opening indent. Do not insert manual spacing or indentation commands at that transition. Check the rendered first page. Leave at least 12 PDF points above page numbers. Move a short bibliography as a unit if necessary. Avoid manual negative spacing and smaller type. Inspect every rendered page, all link targets, wide displays, the imprint and the footer.

On the web retain the same scope, links, credits and dates. Keep displayed mathematics within its container and use 19 px desktop and 18 px narrow-screen prose. Use inline TeX for mathematical expressions in the root catalogue and check its rendered MathML.

## Build and check

Run from a full checkout including the catalogue history. Set `n` to the actual note folder.

```sh
n=results/convex-geometry-and-geometric-probability/edelsbrunner-pach-centrally-symmetric-cubic-voids
python3 tools/check_note_citations.py "$n/note.tex"
python3 tools/check_bibliography.py "$n/refs.bib"
python3 tools/check_note_exposition.py "$n"
python3 tools/build_note.py "$n/note.tex"
```

For inline-only notes without a BibTeX file, omit the bibliography database check. Review every warning. The builder checks citations, compilation, the imprint, unresolved references, overfull boxes and footer clearance before replacing the PDF. Check the source page, mathematical claims, frozen code, link destinations, visual layout and catalogue separately. Record the review under [statistics/reviews](statistics/reviews/README.md).
