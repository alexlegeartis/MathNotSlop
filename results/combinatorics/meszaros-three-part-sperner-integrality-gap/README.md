# A Strict Three-Part Sperner Integrality Gap (Griggs 1991, Mészáros 2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

For a finite ground set partitioned into parts $X_1,\ldots,X_k$, a $k$-part Sperner family contains no distinct $A\subset B$ for which $B\setminus A$ is contained in a single part. A monochromatic chain is an increasing inclusion chain whose entire increase occurs in a single part; singleton chains are allowed. Every $k$-part Sperner family meets each monochromatic chain at most once.

Jerrold R. Griggs, [*Monochromatic chain partition of $B_n$*, Problem Session, Oberwolfach report 43/1991, pp. 17–18](https://oda.mfo.de/bitstream/handle/mfo/579/full-text.pdf?isAllowed=y&sequence=1#page=18), asks, with $S$ the maximum size of a $k$-color Sperner family for the given coloring:

> Prove that $B_n=(2^{[n]},\subseteq)$ can be partitioned into $S$ monochromatic chains.

The three-part specialization was posed explicitly again by András Mészáros, [*New bounds for 3-part Sperner families*](http://mjcnt.phystech.edu/en/article.php?id=103), Moscow Journal of Combinatorics and Number Theory **5** (2015), 255–273, in [Section 4, p. 12, inequality (2) of its published Hungarian version](https://real-j.mtak.hu/6518/13/matlap_2015_2.pdf#page=14), *Új korlátok 3 részes Sperner-családokra*, Matematikai Lapok **21** (2015), no. 2, 1–17:

> Természetes kérdés, hogy az egyenlőtlenség helyettesíthető-e egyenlőséggel.
>
> (A natural question is whether the inequality can be replaced by equality.)

The inequality is

$$
\max\{|\mathcal F|:\mathcal F\text{ is a 3-part Sperner family}\}
\le \min\{|\mathcal C|:\mathcal C\text{ is a monochromatic chain partition}\}.
$$

Mészáros reported no integral/fractional gap for the tested part sizes at most 15 and anticipated one for larger parts. His [Lemma 4.5 and Remark 4.6, p. 13](https://real-j.mtak.hu/6518/13/matlap_2015_2.pdf#page=15), show why the strict gap settles the question.

## Result and scope

For three parts of size 18, the largest three-part Sperner family has at most 2,041,440,823,060,219 members, while a partition of the power set into monochromatic chains requires at least 2,041,440,823,060,220 chains. This disproves the proposed equality of Griggs (1991), reiterated in the three-part case by Mészáros (2015). The bound is certified by an explicit rational solution of the established binomial-weighted line-packing relaxation and a matching dual. A sparse integer linear combination of the equality constraints proves that its optimum is unattainable by an integral solution.

The homogeneous-family reduction, weighted linear relaxation, and chain partition lower bound are known. The finite arithmetic certificate supplies the genuine strict gap for actual binomial weights. No claim is made about the smallest counterexample or the exact integer and chain-partition optima.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the finite rational certificate and proof, checked the original question and related literature, and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified every displayed finite identity by exact arithmetic from the tables, the mathematical reduction and integer contradiction, and the original question and related literature. The review found no mathematical or statement defect and identified the earlier 1991 formulation, incorporated here.
