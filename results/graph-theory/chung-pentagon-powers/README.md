# Pebbling Cartesian Powers of the Pentagon

**Question.** Is the pebbling number of the Cartesian product of $d$ copies of the five-cycle equal to $5^d$? [Chung (1989), Question 5, p. 472](https://pesc.coppe.ufrj.br/~celina/cursos/cps845/Chung1989.pdf#page=6).

**Answer.** Yes, for every $d\ge1$. We also prove the odd two-pebbling property in every dimension.

**Status:** Unconditional computer-assisted proof via reduction to [Herscovici’s product theorem](https://doi.org/10.1016/j.disc.2025.114943). The finite certificate is for a two-dimensional lemma only. This answers Question 5, not the general product question (Question 3).

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Certificate](traces.txt) · [Python checker](check.py) · [C++ generator and checker](verify.cpp)

## Verification

From this directory, run the independent backward-demand checker with Python 3 (standard library only):

```sh
python3 check.py
```

Expected output:

```text
Verified 3913703 configurations with 396 traces.
```

To generate the witnesses from scratch and verify them a second way, using the greatest initial deficit at each vertex over all move prefixes:

```sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify replay.txt
cmp traces.txt replay.txt
```

The seven values of the source pile size $H$ cover all odd cases from 3 through 15. Even piles and piles of size at least 16 are treated analytically. Section 5 of the proof describes the encoding and explains why no exhaustive search over failed move sequences is required.

OpenAI Dot developed the argument, wrote and ran the certificate checks, and assisted in drafting the note.

[check.py](check.py) verifies the edges and inclusions using integer bitsets; [verify.cpp](verify.cpp) independently generates witnesses and propagates sufficient sets to supersets.
