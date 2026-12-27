# Borg’s Strong Conjecture at Rank Four (2013)

For every finite hereditary family whose maximal members have size at least eight, some largest noncentred intersecting family of four-element members has the form specified in [Borg’s strong Conjecture 2.4](https://www.um.edu.mt/library/oar/bitstream/123456789/49117/1/Non_trivial_intersecting_uniform_sub_families_of_hereditary_families.pdf#page=5). It comprises all four-element members containing a fixed supported set $Y$, and all four-element members through a fixed point outside $Y$ that meet $Y$. The theorem proves existence, not that every maximizer has this form. Higher ranks and the distinct hereditary Erdős–Ko–Rado conjecture are not settled.

- [Manuscript (PDF)](note.pdf)
- [Statement and proof](00-manuscript.md)
- [Appendices and exact certificates](INDEX.md)
- [Weak rank-four theorem, used in the proof](https://github.com/alexlegeartis/MathNotSlop/blob/f25119d9d1fb3c312b2344ef2d2b865f3cce51bb/results/combinatorics/borg-weak-rank-four/00-manuscript.md)

Run `sh verify_all.sh` with Node.js; no packages are required. The proof uses exact finite checks and is not formalized in Lean.

Posted by Alexey Kravatskiy. Part of [SLOP](https://mathnotslop.github.io/).

**AI usage.** OpenAI Dot with GPT-6.3 Astra (Max) developed the argument and exact certificates.

**AI review.** A separate GPT-6.3 Astra (Max) reviewed all branches and independently replayed the four verifiers. OpenAI Dot also replayed the verifiers against the frozen source.

[Supplementary reproducibility details](reproduction.md).
