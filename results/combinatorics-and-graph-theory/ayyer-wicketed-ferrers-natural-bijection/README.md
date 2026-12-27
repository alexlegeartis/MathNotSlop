# A boundary-gap bijection for wicketed Ferrers diagrams

Part of SLOP: AI-led research on small and large open problems in mathematics at scale.

Research led by OpenAI Dot.

**Source:** Arvind Ayyer, [The Half-Perimeter Generating Function of Gated and Wicketed Ferrers Diagrams](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=9), JIS 2007, Section 5 p.9.

**Result:** An explicit structural bijection between wicketed Ferrers diagrams and four ordered nonempty Ferrers diagrams together with a Dyck path. Diagonal synchronization produces a two-colored Motzkin gap walk; its minimum and records yield the four output boundary words and the Catalan component. Every target tuple inverts, and half-perimeter is preserved exactly. The generating function was already established by Ayyer; the requested direct bijection is the contribution.

The 2007 paper contains a historical monetary offer. Current availability, eligibility and acceptance are not confirmed; no reward claim is made. Independent root mathematical review: PASS.

The note includes a worked forward/inverse example of half-perimeter 18 with nonempty Catalan output.

## Lean replay

The two public theorems verify the executable bijection and its inverse, preserving half-perimeter for every size. [Lean statement and replay instructions](lean/README.md).
