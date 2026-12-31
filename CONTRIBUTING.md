# Contributing a research note

Fork this repository and open a pull request from a branch in your fork. A note may be written with or without AI. Lean formalization is optional. Start with the [shared note style and template](STYLE.md), the [author instructions](templates/prompts/note-author.md) and the [independent review procedure](REVIEW.md).

Give the original question and its source, state the result and its hypotheses, and include a proof. For a proposed reduction, identify the unproved implication or lemma and separate it from what is proved. Say what remains open if the result is partial or conditional. For a Lean formalization put one link to the code folder at a full commit in the Verification footnote. Identify the exact declaration in the code package and document every additional premise and any missing step in the paper.

## Original question

Explain the setting, the closest known result and the remaining question. Give an attributed paraphrase and a precise reference. If the wording matters use a short verbatim excerpt with its page reference in a centered PDF block and a Markdown block quote. Connect the question to the theorem and state exactly how much it resolves.

## Catalogue labels

For each new catalogue row, add its folder slug to `result-types.json`. Use the type of result actually obtained, not the method of verification:

- **Proof:** settles the stated question. **Proof via reduction:** settles it using an already established theorem.
- **Restricted proof:** proves the result only for a subclass or range.
- **Conditional proof via reduction:** proves that a named open assumption implies the stated result. Give the assumption and direction of implication in the abstract and the catalogue. **Reduction** is the older catalogue label; inspect the argument before changing it.
- **Proposed reduction (unproved):** the implication itself has not been established. State exactly what is missing at the start of the PDF and Markdown versions and on the catalogue card. Present it as a research direction, not as a solved question or a conditional proof. Include only substantial proposals whose formulation and missing step have been independently checked.
- **Refutation / Counterexample:** state the exact claim that fails. **Bounds / Certified approximation:** do not claim an exact optimum or classification.
- **Finite verification:** checks a bounded range. **Case reduction / Reformulation:** simplifies the question without settling it. **Example:** exhibits a construction without claiming a classification.

Use the README catalogue's Status cell for the precise scope and what remains open. Add `result-scopes.json` metadata if the note needs a shorter scope line next to its type badge. Keep the mathematical claim and Lean verification status separate.

## Related Work

Keep the scientific PDF and Markdown proof free of implementation-language and file-name details. Describe the mathematical algorithm and exact certificate in the note; put code and reproduction instructions in the package README and supporting artifacts. Preserve language-specific requirements only when part of the exact original problem. See [STYLE.md](STYLE.md#mathematical-exposition-and-reproducibility).

In both PDF and Markdown, weave the comparison into the opening of a short note. Place a longer discussion before the theorem or after the proof. Compare the exact statement and the main proof step against the original literature and work from 2025 onward through the date of publication, including AI-assisted preprints and equivalent formulations. Cite the version and the specific theorem or section. Say whether a source already proves the same result, supplies an input, or addresses a different scope. Do not claim priority or independence from search order alone.

Follow the [bibliography capitalization guide](STYLE.md#bibliography-capitalization) when preparing references. Protect names in BibTeX titles and verify the rendered bibliography.

## Attribution

Name the mathematical authors in the byline. Identify the person who posted the note separately when known. Record any AI credit below the authors and as a standalone sentence in the note README, such as **Assisted by OpenAI Dot** or **Research led by OpenAI Dot**, according to what it did. Add the actual model and reasoning level in parentheses when recorded. The [series imprint](STYLE.md#first-page) goes above the title; the shared LaTeX package and website add it. Do not list the tool as a mathematical author.

- **AI Usage:** If AI was used, name the tool, the model, and the reasoning level when known. Describe what it did, such as proposing a reduction, drafting a proof, or formalizing a lemma.
- **AI Reviewers:** If a separate AI review took place, identify the tool, model, and reasoning level when known, and state what it checked. Do not describe AI review as human peer review or as Lean verification.

For example: “OpenAI Dot (Astra 6.3, Max reasoning) developed the initial argument.” Use the actual tool in each case, whether Dot, Codex, ChatGPT, or another system. Omit model or reasoning details that were not recorded.

## Collection citation

Use [the shared entry](CITATIONS.bib) and [note locators](CITING.md). Keep the note author separate from the collection authors. In the note README, record `Written by ….` and `Posted by ….` separately when applicable.

Do not insert the umbrella SLOP entry into individual note References. The collection citation is for readers citing the note externally; use the series imprint and note number for membership. Remove the umbrella key from the research `refs.bib` and any `\cite` or `\nocite` in the note, preserving the external citation records and legitimate references to distinct research results. New and revised notes must pass `tools/check_note_citations.py` (also called by the note builder).

`note-numbers.json` freezes the initial assignments. Never reorder, delete or reuse them. The site and PDF tool replay subsequent first listings in the root README along the first-parent history of main, sorting simultaneous additions by their original folder names. No registration commit is needed. Use `python3 tools/note_numbers.py` to print the current mapping, or append a slug to look up one number. A new draft has no number until listed on main. Rebuild published PDFs normally from a full checkout to include the number.

Keep existing slugs. If a rename is unavoidable, map all former slugs directly to the new one in `note-aliases.json` in the same commit. Never combine two numbered notes into one number. Retain withdrawn notes as archive pages at their original URLs.

## Revision and review

Keep the first publication date and add the latest revision date. Use an independent Revision history heading and a permanent link to the previous paper. Distinguish a new proof from a correction and explain any changed statement beside the theorem. Reread the whole argument and use [the independent reader instructions](templates/prompts/note-reviewer.md) before release. Verify every corollary and external theorem even after formalization.

## PDF layout check

Build with `python3 tools/build_note.py path/to/note.tex` from the repository root. This compiles the PDF, checks the top imprint and footer clearance, and only then replaces the output. Keep the standard body area and footer separation. Do not use `\enlargethispage` or negative vertical space to squeeze references onto the previous page. If they do not fit, let them continue on the next page. Before publishing, visually inspect the bottom of every rendered PDF page at reading size and leave at least one body line of clearance above the page number, including on bibliography pages.
