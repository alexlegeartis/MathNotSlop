# SLOP research-note style

Use the [LaTeX template](templates/latex/note-template.tex) and [shared style package](templates/latex/slopnote.sty) for new notes. The style is for research notes, not a replacement for an external journal's or arXiv submission's requirements.

## First page

1. Start with **Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)**, once, on its own line **above** the title. The words “Part of” are not linked. LaTeX prints the line automatically; the site inserts it before the note heading.
2. Use a short title describing the result, with the **original question year**. The date of publication, if supplied, belongs separately below the byline.
3. List the human authors. Identify the poster separately when different or useful. Use **Research led by** for documented agent-led research and **Assisted by** when the tool helped with human-led work. Name the actual tool; add model and reasoning level when known. Do not infer the tool’s role from the presence of AI credit. For an OpenAI Dot-led note, the ordinary credit line is **Research led by OpenAI Dot**. Do not append “independently reviewed,” a review verdict, or a verification badge to the byline; describe documented review in the separate **AI Reviewers** section.
4. Use a short abstract that says what was proved and, if needed, what was not. Open with a self-contained mathematical statement of the result, not a conversational “Yes.” or “No.” Include the scope and main mechanism when they help the reader. A mathematical quantifier such as “No nonzero operator …” is fine.

## Readable mathematical layout

- PDF: A4, 12 pt body and abstract, a regular-weight 17 pt title, a centered abstract heading with an inset abstract, and 12 pt section headings. Keep one-inch margins and slightly open leading. Use the same readable size for references, the quoted question, and its source. Avoid small-print blocks and manual negative spacing. Let content continue onto a new page rather than compressing it. If a short bibliography would otherwise split across pages, give it a fresh page without shrinking the type or moving the footer.
- Web: use the note's prose styles, 19 px at the default browser font size on desktop and 18 px on narrow screens. Keep formulas within their containing block (allow horizontal scrolling for long displays).
- Catalogue (root `README.md`): write mathematical expressions with indices, powers, operators, or nested delimiters as inline TeX in `$...$` (for example `$\exp(-I_q(t))$` or `$m^{-1}(1+O(m^{-1/2}))$`). Do not use caret-parentheses or raw underscore notation outside math delimiters. Check the rendered MathML in the catalogue card as well as the note.
- Number theorems and equations when the text refers to them. Define notation before using it. Use a display for an equation that does not fit the text line. Keep the default footer and at least 12 PDF points of clear space above the page number.

## From question to proof

Explain the original setup in a sentence or two, then put a short **verbatim** quotation in a separate centered block and cite the exact source page and label. Use a Markdown block quote online. If the original words are unavailable, label a paraphrase and cite the source you actually used. State the new result separately, with full hypotheses and scope. Use **Related Work** to compare the exact statement and the decisive proof step against both the original literature and work from 2025 onward, including relevant AI-assisted results. Describe **AI Usage**, **AI Reviewers**, and Lean status separately where applicable.

## Mathematical exposition and reproducibility

The note should be understandable to a researcher who has not seen the AI conversation, earlier versions, or the formalization. Define the full expression or mathematical object being studied before naming its parts. Define symbols, domains, and conventions on first use (including auxiliary sets and boundary cases); give an elementary example when a new operator is central. Explain the role of the main estimate before proving it, number equations that are reused, and make each transition explicit. Do not use words like “extraction,” “labels,” “coefficient,” or “nodes” without specifying which mathematical object they denote. Keep exposition corrections distinct from mathematical corrections in the review log.

Write the research note (both `note.tex` and `proof.md`) as a scientific article. State finite enumerations, algorithms, recurrences, pruning rules, exact arithmetic and certificate results in mathematical terms, with enough detail to understand and verify the proof. Do not name implementation languages, libraries, executable file names, scripts, commands or runtime diagnostics in the scientific prose, abstract or AI declaration. Keep executable artifacts and instructions for reproducing them in the package README and supporting files. A statement that a computation is exact or that a formalization was checked is appropriate; do not disguise computational evidence as an analytic proof. If the original question expressly concerns an implementation language or a code-length requirement, preserve that exact requirement and the bibliographic source, but put the implementation and command-line instructions in supplementary material.

## Bibliography capitalization

Check names and mathematical notation against the original publication. In a BibTeX
`title`, the outer delimiters alone do not protect capitals. Use an extra pair of
braces around each name, acronym or case-sensitive expression, for example

```bibtex
title = {One application of {Ptolemy}'s theorem},
```

Protect the whole title with double
braces when its exact capitalization is intentional. Check the final PDF for
names already lowercased in imported metadata or hand-written references.

## Bibliography content

References identify publications; they do not narrate the research. Keep author
names, titles, venues, publication dates, editions, article/page ranges,
identifiers and source links. Put the particular page, theorem or problem
cited in the corresponding sentence or original-question source block.
A numbered problem or chapter that is itself the cited bibliographic item
may be identified in its entry. Prize details, proof roles, prior-art
comparisons and access limitations belong in the text, not in the reference
entry. Preserve a source's genuine publication status, language and version.
Use `tools/check_bibliography.py` to screen BibTeX entries for contextual
commentary; warnings require editorial review rather than blind deletion.
For electronic references, print a clickable DOI or exact arXiv identifier where one exists. Otherwise link the publication title directly to its stable source. Do not append generic link labels such as “Online version” or “Full text” simply to make a URL visible. Preserve meaningful version and edition details; do not duplicate the same identifier.

## No umbrella self-citation in individual notes

The SLOP series imprint identifies a note as part of the collection. Do not add the umbrella paper (Kravatskiy and Oseledets, key `kravatskiy2026slop`) to that note's research bibliography or cite it solely for collection membership. Do not use a separate “Citation” section inside the research note to force this entry into References. Remove unused umbrella entries from `refs.bib` and any generated Markdown bibliography. The public external citation record in `CITATION.bib`, the shared `CITATIONS.bib`, and the website's citation buttons are correct; leave them intact. Genuine citations of separate previous results should identify those results precisely.

Run `python3 tools/check_note_citations.py path/to/note.tex`. The builder rejects umbrella self-citations in individual research notes.

## Build and check

From the repository root, run `python3 tools/build_note.py path/to/note.tex`. For notes with `\bibliography`, the builder runs BibTeX after the first LaTeX pass and then runs LaTeX twice more. With standard `plain`, `unsrt`, `alpha` and `abbrv`, it preserves the capitalization in the database and warns about entries whose titles would change under the original style. Add protective braces so direct BibTeX builds also work. Notes with inline bibliographies still use two LaTeX passes. The builder checks unresolved references, overfull boxes, the top imprint and footer clearance before replacing the output PDF. Include `slopnote.sty` alongside the TeX if distributing a self-contained source archive. Visually inspect the title, quote, wide displays, and footer on every rendered page. The automated check does not validate the mathematics.
