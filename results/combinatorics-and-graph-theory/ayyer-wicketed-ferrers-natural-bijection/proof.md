# A boundary-gap bijection for wicketed Ferrers diagrams (2007)

Alexey Kravatskiy · December 26, 2026 · Revised December 27, 2026

[Paper](note.pdf) · [Lean proof](lean/Wicket.lean) · [Replay and proof guide](lean/README.md)

## The question

A Ferrers diagram has one or more left-aligned rows of positive lengths increasing weakly from bottom to top. Remove a second such diagram, translated by integers without rotation or reflection, strictly inside the first. The result is a wicketed diagram. Ayyer asks for a

> nice, natural bijection between the set of wicketed Ferrers diagrams, and the union of four sets of Ferrers diagrams and the set of staircase polygons

[Arvind Ayyer, *The Half-Perimeter Generating Function of Gated and Wicketed Ferrers Diagrams*, JIS 10 (2007), §5, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=9)

We read the target as the product in equation (20). Footnote 2 permits any Catalan family. Write $s(F)$ for width plus height, the half-perimeter of a Ferrers diagram.

**Theorem.** Wicketed diagrams with outer diagram $O$ and hole $I$ correspond bijectively to ordered tuples $(F_1,F_2,F_3,F_4,T)$ of four nonempty Ferrers diagrams and a possibly empty Dyck path, with

$$
s(O)+s(I)=s(F_1)+s(F_2)+s(F_3)+s(F_4)+|T|.
$$

The construction uses parenthesis matching twice. The first matching tells us how many boundary runs to pair. The second lets us read the unpaired runs from a single binary word.

## From rows to a walk

Use zero-based row indices and write $O_j,I_j$ for widths. If $(A,B)$ is the bottom left corner of the hole and the heights are $H,h$, strict containment means

$$
A,B\ge1,\qquad B+h<H,\qquad A+I_j<O_{B+j-1}\quad(0\le j<h).
$$

The bottom right corner of each inner row must clear the outer row immediately below it. All higher rows are at least as wide. Compare [Ayyer's Definition 3, Figure 4 and §§3.1–3.2](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=4).

The southeast boundary, read from southwest to northeast, is a word in $E,N$ starting with $E$ and ending with $N$. Conversely, recording the number of east steps before each north step recovers the rows. Write $x_V(t)$ for the number of east steps in the first $t$ letters of $V$, taking the entire word if $t>|V|$.

For integers $x\ge0$ and $1\le y\le H$ we have

$$
x_O(x+y)>x\quad\Longleftrightarrow\quad x<O_{y-1}.
$$

Both say the $(x+1)$-st east step precedes the $y$-th north step. Apply this at each translated inner vertex. On row $j$ the largest abscissa occurs just before its north step, and the final vertex has the same abscissa as its predecessor. Thus, given the left, bottom and top clearances, the row tests are equivalent to

$$
G(k)=x_O(A+B+k)-A-x_I(k)>0\qquad(0\le k\le |I|).
$$

Cut $O=P\,S\,Q$ with $|P|=A+B,\ |S|=|I|$. Right and top clearance give $|Q|\ge2$. Pair $S$ with $I$ in order. The walk $G-1$ is nonnegative. Set aside the first and last pairs, whose inner letters are $E,N$, even when $|I|=2$. The remaining walk $M$ runs from $a$ to $b$ with steps

$$
U=(E,N),\qquad D=(N,E),\qquad F_E=(E,E),\qquad F_N=(N,N)
$$

of increments $1,-1,0,0$. Let $\epsilon$ indicate that $S$ starts with $N$, and $\eta$ that it ends with $E$. Then $G(0)=a+1+\epsilon$ and $G(|I|)=b+1+\eta$.

## Two free words and two lists

Let $Q^*$ be $Q$ reversed with $E,N$ exchanged. Counting coordinates on the first and last common diagonals gives

$$
\#_E P=A+G(0),\qquad \#_E Q^*=H-B-h+G(|I|).
$$

Both $P,Q^*$ start with $E$. Write $R(k)=N^k E$ and let $V(0)$ be empty, $V(k+1)=R(k)$. Peel off runs through the required east steps to obtain

$$
\begin{aligned}
P &= E\,R(p_1)\cdots R(p_a)\,R(u)\,V(v)\,W_1,\\
Q^* &= E\,R(q_1)\cdots R(q_b)\,R(w)\,V(z)\,W_2.
\end{aligned}
$$

Take the optional blocks precisely when $\epsilon=1$ and $\eta=1$, respectively. The remaining words $W_1,W_2$ are unrestricted.

This step is reversible. The tests $v>0$ and $z>0$ recover the flags. Rebuild the boundaries and set

$$
A=1+\#_E W_1,\qquad B=|P|-A=\#_N P+G(0).
$$

The top clearance is $1+\#_E W_2$. The restored endpoint gaps and the nonnegativity of $M$ give every row test.

## One factorization used twice

Match each $D$ to the most recent unmatched $U$ if possible, ignoring flats. The unmatched letters are downs followed by ups. Cutting at them factors any word uniquely as

$$
J(X,C,Y)=X_1D\cdots X_\ell D\,C\,UY_1\cdots UY_r.
$$

Each intervening word is an excursion, returning to its starting level without dipping below it. No matched pair straddles an unmatched letter, and conversely excursions match internally. Lists and excursions may be empty. An excursion without flats is a Dyck word.

Apply this to $M=J(X,K,Y)$. Its minimum $m$ occurs in the middle, so $a=m+\ell,\ b=m+r$. The first $m$ runs on each side now pair off. Define

$$
W_3=D^u(U^{1+p_1}D^{1+q_1})\cdots(U^{1+p_m}D^{1+q_m})U^w.
$$

Every binary word has exactly this form by maximal runs. This recovers $u,w,m$ and both initial lists.

Turn a two-coloured Motzkin excursion $Z$ into a nonempty Dyck word $\Phi(Z)$ by substituting $UU,DD,UD,DU$ for $U,D,F_E,F_N$ and enclosing the result in $U,D$. At pair boundaries the new height is twice the old height plus one, so even a $DU$ starting at height one is safe. Conversely, after stripping the end letters of any nonempty Dyck word, pair boundaries have odd positive height, so decoding gives an excursion. Split at the first return

$$
\Phi(K)=U\,C\,D\,T.
$$

This yields two independent Dyck words. Keep $T$ as the Catalan output.

For each $X_i$, write $p_{m+i}$ empty Dyck words followed by $\Phi(X_i)$. Append $v$ more empty words to the resulting list $L$. Form $R'$ likewise from the $Y_j,q_{m+j}$ and $z$. Now set

$$
W_4=J(L,C,R').
$$

The same matching, this time without flats, recovers exactly $L,C,R'$ from **any** binary word. Nonempty entries mark the excursions to decode. Count consecutive empties before each mark to recover its run. Trailing empties give $v,z$, including the whole list if unmarked. Together with $W_3$ and $T$ this reconstructs all the data, including $K=\Phi^{-1}(UCDT)$. Placing $K$ at height $m$ ensures the reconstructed walk is nonnegative.

## Weight and example

Each $R(p_i)$ contributes $1+p_i$ letters, either in a run of $W_3$ or as unmatched downs in $W_4$. The $R(q_j)$ contribute symmetrically. The four free runs contribute $u+w+v+z$ letters. Each $X_i$ and its unmatched step cost $2|X_i|+2=|\Phi(X_i)|$, likewise for $Y_j$, and $2|K|=|C|+|T|$. The first $E$ and the mandatory run's final $E$ on each side, plus the two set-aside pairs, leave eight letters. Thus

$$
s(O)+s(I)=8+\sum_{i=1}^4|W_i|+|T|.
$$

Identify $U,D$ with $E,N$ and enclose each $W_i$ by $E,N$ to obtain $F_i$. This accounts for the eight letters and proves the theorem.

For example take $P=ENENE,\ S=ENNEN,\ Q=NNN,\ I=EENNN$ and $(A,B)=(1,4)$. The gaps are $2,2,1,1,2,2$, giving $M=DF_NU$. Here $a=b=1,\ m=0,\ p_1=u=1,\ q_1=v=w=z=0$. Both side excursions are empty, and $\Phi(F_N)=UDUD$ gives empty $C$ and $T=UD$. With $\lambda$ denoting the empty word, the output before enclosure is

$$
(\lambda,\lambda,D,D(UD)D\,U(UD),UD).
$$

Matching in $W_4$ leaves positions $1,4,5$ unmatched. The first down has an empty decoration and the second has $UD$, giving $p_1=1$. The weight is $8+1+7+2=18$. The [executable example](lean/Examples.lean) goes all the way back to the row lists $(1,2,4,4,5,5,5,5)$ and $(2,2,2)$ and offset $(1,4)$.

## Related Work

[Ayyer, Theorem 2 and (20)](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=8) proved the enumeration. [Appendix A](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=10) and his [2008 dissertation, §4.4 and Appendix C](https://sites.math.rutgers.edu/~zeilberg/Theses/ArvindAyyerThesis.pdf#page=91) describe the obstacle posed by inner boundary clearance. The map $\Phi$ is classical. See [Lemus Vidales, Lemma 2.0.1](https://people.brandeis.edu/~gessel/homepage/students/lemusthesis.pdf#page=19). The construction here uses the unmatched letters to carry exactly the runs left over by that clearance.

The wicketed sequence is [A133106](https://oeis.org/A133106) and the gated sequence [A133107](https://oeis.org/A133107), interchanged in the article. Searches for wicketed diagrams and Ferrers punctures, including 2025–2026 results indexed for arXiv, Hexagon and GitHub, located no other solution. We make no priority claim.

## Lean verification

[Wicket.ayyer_bijection and Wicket.fixed_half](https://github.com/alexlegeartis/MathNotSlop/blob/a3251fe2b3b81141a2c5365cd6acf6b7a730964b/results/combinatorics-and-graph-theory/ayyer-wicketed-ferrers-natural-bijection/lean/Wicket.lean#L45-L59) check both inverse laws, the half-perimeter identity and the restriction to every size. [Replay instructions and a crosswalk](lean/README.md) give the version, commands and axiom dependencies.

Ayyer's 2007 offer was 50 units of the winner's chosen currency, with Kuwaiti dinars and rupees given as examples. Current availability, eligibility and the author's judgment of naturalness remain unconfirmed. No award is claimed.

## AI Usage

OpenAI Dot developed the proof under Alexey Kravatskiy's direction. OpenAI Codex formalized it and revised the exposition, including the discrete row test and shared matching argument.

## AI Reviewers

A separate OpenAI Dot review checked the original argument against the source. No human refereeing or prize adjudication is claimed.
