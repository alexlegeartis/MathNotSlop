# MathNotSlop: instructions for agents

Read [STYLE.md](STYLE.md) and [CONTRIBUTING.md](CONTRIBUTING.md) before writing, reviewing, or posting a note. Apply the following checklist to the PDF, the Markdown proof, and the catalogue.

- Give the question's original year and source. Before the new theorem, introduce enough context to make the original question intelligible, then quote the shortest exact passage that states it. Put it in a separate centered block in the PDF and a block quote in Markdown, with a direct citation to the source page and question or theorem number. Label any paraphrase and distinguish what we prove from what the source asks.
- Add a precise result type in `result-types.json`. Keep scope and Lean verification separate. Put case notes for a single question under its main result in `result-families.json` rather than adding duplicate top-level cards. Keep their individual links.
- Include a dedicated **Related Work** section in every research note, in both the PDF and the Markdown proof. A bibliography or citations in the introduction do not replace the section. Check both the exact statement and the key proof step against the original literature and explicitly search work from **2025 onward** through the date of publication, including recent AI-assisted results on arXiv, Hexagon, and relevant public repositories. Search equivalent formulations as well as the problem name. Cite the relevant versions and theorem or section numbers; say which source already proves the same result, provides an input, or addresses a different scope. If no exact match is found, do not infer priority or independent discovery.
- Put the human authors in the title block. Put documented AI credit on its own line in the title block and as a standalone sentence in the note README. Use **Research led by** or **Assisted by** according to the actual role; name the recorded tool, model, and reasoning level. Keep **AI Usage** and **AI Reviewers** separate where applicable.
- Put the series imprint on its own line **above the note title** in both PDF and HTML, exactly once. Use the shared [LaTeX package](templates/latex/slopnote.sty) rather than inserting the imprint manually. Link the **entire** series name, including the acronym and its expansion. Leave the words **Part of** unlinked. The exact LaTeX is:

  ```tex
  Part of \href{https://mathnotslop.github.io/}{SLOP: Solving Small and Large Open Problems}
  ```

- Before publishing, check the catalogue card, build and check the PDF with `python3 tools/build_note.py path/to/note.tex`, and inspect the rendered title block, the **Related Work** section, and any changed pages. Do not describe a bounded computation, a reduction to an open assumption, or closely related work as a full solution.
- Keep the standard body area and footer separation. Do not use `\enlargethispage` or negative vertical space to squeeze references onto the previous page. If they do not fit, let them continue on the next page. Before publishing, visually inspect the bottom of every rendered PDF page at reading size and leave at least one body line of clearance above the page number, including on bibliography pages.
