# MathNotSlop: instructions for agents

Read [CONTRIBUTING.md](CONTRIBUTING.md) before writing, reviewing, or posting a note. Apply the following checklist to the PDF, the Markdown proof, and the catalogue.

- Give the original question, its year, and a link to its source. State what is proved, under which hypotheses, and what remains open.
- Add a precise result type in `result-types.json`. Keep scope and Lean verification separate. Put case notes for a single question under its main result in `result-families.json` rather than adding duplicate top-level cards. Keep their individual links.
- Include a dedicated **Related Work** section in every research note, in both the PDF and the Markdown proof. A bibliography or citations in the introduction do not replace the section. Check both the exact statement and the key proof step against the original literature and explicitly search work from **2025 onward** through the date of publication, including recent AI-assisted results on arXiv, Hexagon, and relevant public repositories. Search equivalent formulations as well as the problem name. Cite the relevant versions and theorem or section numbers; say which source already proves the same result, provides an input, or addresses a different scope. If no exact match is found, do not infer priority or independent discovery.
- Name the human authors in the title block. If OpenAI Dot assisted, put **Assisted by OpenAI Dot** on its own line under the authors and in the note README. Keep the tool, model, and reasoning level (when known) in **AI Usage** and **AI Reviewers** where applicable. Do not attribute use that was not recorded.
- Link the **entire** series name, including the acronym and its expansion. Leave the words **Part of** unlinked. The exact LaTeX is:

  ```tex
  Part of \href{https://mathnotslop.github.io/}{SLOP: Solving Small and Large Open Problems}
  ```

- Before publishing, check the catalogue card, rebuild the PDF, and inspect the rendered title block, the **Related Work** section, and any changed pages. Do not describe a bounded computation, a reduction to an open assumption, or closely related work as a full solution.
