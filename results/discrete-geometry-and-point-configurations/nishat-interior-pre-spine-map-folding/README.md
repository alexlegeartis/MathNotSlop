# Nishat's Interior Pre-Spine Map-Folding Conjecture

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[Nishat (2013), Chapter 5, p.61](https://dspace.library.uvic.ca/server/api/core/bitstreams/13a092b9-276f-47a4-a879-3c033183e7b5/content#page=73) conjectures that a two-row map with identical upper-rib labels and exactly the interior pre-spine pairs is unfoldable for every width \(n\ge6\).

We prove the complete all-width statement by a finite three-column suffix induction. Noninterleaving of same-side hinges forces alternating states that cannot accept a final column, for both spinal orientations. This is not a finite-width enumeration. Run `python3 verify.py` to replay every exact transition.

[Note (PDF)](note.pdf) · [Exact checker](verify.py) · [References](refs.bib) · [BibTeX](CITATION.bib).

**AI Usage.** OpenAI Dot developed the proof and exact checker. **AI Reviewers.** An independent OpenAI reviewer passed the all-width proof and primary scope.
