# Citing SLOP

## Reference for the online collection

Alexey Kravatskiy and Ivan Oseledets. *SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale*. 2026. [Math Not Slop research overview](https://mathnotslop.github.io/overview/).

```bibtex
@misc{kravatskiyoseledets2026slop,
  author = {Kravatskiy, Alexey and Oseledets, Ivan},
  title  = {{SLOP}: AI-Led Research on Small and Large Open Problems in Mathematics at Scale},
  year   = {2026},
  url    = {https://mathnotslop.github.io/overview/}
}
```

Use one bibliography entry for the collection. For a particular note, identify it by title and author, and link its title to the note when possible. Give a theorem number in the text only when citing a particular theorem.

> See Kravatskiy and Oseledets (2026), [“The non-induced oriented Erdős–Hajnal dichotomy”](https://mathnotslop.github.io/notes/noninduced-oriented-erdos-hajnal/) by Alexey Kravatskiy.

The note page's citation button inserts the title and author into the same BibTeX entry:

```bibtex
note = {``The non-induced oriented Erd{\H{o}}s--Hajnal dichotomy'' by Alexey Kravatskiy}
```

When citing several notes, use one bibliography entry without the `note` field and give the individual notes in the text. The canonical URL identifies the current overview. To specify an exact revision, use its commit-pinned source link.

## Standalone and version-specific citations

The collection byline does not transfer to the notes. [CITATIONS.bib](CITATIONS.bib) holds the collection entry, and [NOTE-CITATIONS.bib](NOTE-CITATIONS.bib) preserves optional standalone-note records. Cite relevant prior work separately and preserve any stated hypotheses or limits.
