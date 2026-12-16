# MathNotSlop: instructions for agents

Read [CONTRIBUTING.md](CONTRIBUTING.md) before writing, reviewing, or posting a note. Apply the following checklist to the PDF, the Markdown proof, and the catalogue.

- Give the original question, its year, and a link to its source. State what is proved, under which hypotheses, and what remains open.
- Add a precise result type in `result-types.json`. Keep scope and Lean verification separate. Put case notes for a single question under its main result in `result-families.json` rather than adding duplicate top-level cards. Keep their individual links.
- In **Related Work**, check both the exact result and the key proof step against older and recent work, including AI-assisted work. Cite the relevant version, theorem, and scope. Distinguish the same theorem, an overlapping proof step, and a different result. Do not infer priority or independent discovery from a failed search.
- Name the human authors in the title block. If OpenAI Dot assisted, put **Assisted by OpenAI Dot** on its own line under the authors and in the note README. Keep the tool, model, and reasoning level (when known) in **AI Usage** and **AI Reviewers** where applicable. Do not attribute use that was not recorded.
- Link the **entire** series name, including the acronym and its expansion. Leave the words **Part of** unlinked. The exact LaTeX is:

  ```tex
  Part of \href{https://mathnotslop.github.io/}{SLOP: Solving Small and Large Open Problems}
  ```

- Before publishing, check the catalogue card, rebuild the PDF, and inspect the rendered title block and any changed pages. Do not describe a bounded computation, a reduction to an open assumption, or closely related work as a full solution.
