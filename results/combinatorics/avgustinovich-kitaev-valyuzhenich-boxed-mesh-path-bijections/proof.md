#### Original question.

An increasing triple of entries is a boxed $123$ if the rectangle between its first and last points contains no extra point of the permutation diagram. Avgustinovich, Kitaev and Valyuzhenich (Avgustinovich, Kitaev, and Valyuzhenich 2013, sec. 5, final paragraph) ask for a structural bijection from permutations avoiding both classical $231$ and boxed $123$ to the path families enumerated by the same shifted generalized Catalan sequence. This is p. 13 of the December 2011 preprint, published online in 2012 and in print in 2013. Their Theorems 5 and 6 already enumerate the permutations; the question is how to construct the paths bijectively.



**Theorem 1**. *For every $n\ge0$, permutations of length $n$ avoiding $231$ and boxed $123$ are in bijection with both:*

1.  *Motzkin paths of length $n+1$ containing no peak $UD$, with ascents corresponding in number to up-steps;*

2.  *Dyck paths of semilength $n$ containing neither $UUU$ nor $DDD$, with ascents corresponding in number to occurrences of $UU$ (and also of $DD$).*



#### The root decomposition.

Write a nonempty permutation as $LNR$, where $N$ is its maximum. The proof of Theorem 6 in (Avgustinovich, Kitaev, and Valyuzhenich 2013) gives the following split; we include the relevant checks. Avoiding $231$ forces every label in $L$ to be smaller than every label in $R$. If $L$ is empty there is no further boundary constraint. If $L$ is nonempty and has at least two entries it ends with a consecutive-value descent $c+1,c$: an ascent would form a boxed triple with $N$, and a nonconsecutive descent would form $231$ with an earlier intermediate value. If also $|R|\ge2$, the two smallest labels $d,d+1$ in $R$ occur as an adjacent descent $d+1,d$. In the opposite order they form a boxed triple with the last point of $L$; an intervening label in the descending order would form $231$.

These conditions suffice when $L$ and $R$ themselves avoid both patterns. For an increasing triple with two entries from $L$ and highest entry $N$ or from $R$, the last entry $c$ of $L$ is greater than its first entry, by $231$-avoidance. If $c$ is not selected it blocks the rectangle; if selected as the middle entry, its predecessor $c+1$ blocks it instead. For one left and two right entries, the least right label $d$ lies before the larger right entry (otherwise the two right entries followed by $d$ form $231$). If not selected, $d$ blocks; otherwise its predecessor $d+1$ blocks. These exhaust all triples spanning the split.

Collapse the final pair of $L$ if $|L|\ge2$, and similarly collapse the smallest pair of a nonempty $R$ if $|R|\ge2$; a singleton collapses to the empty permutation. Standardize the remaining labels. The resulting operands $L'$ and $R'$ are arbitrary smaller avoiders. Inverse expansion replaces the last letter of $L'$ or minimum letter of $R'$ by a consecutive-value adjacent descent. A $231$ occurrence cannot use both new letters: they would need to be the last two selected letters, with another selected value between their ranks. Likewise an increasing triple can use at most one. A boxed triple after expansion collapses to one before expansion. Conversely a boxed triple using the expanded letter can be lifted by choosing the smaller new value at the last position in the left-block case, or the larger new value at the first selected position in the right-block case. The twin not chosen lies outside the height interval. A boxed triple not using that letter is preserved. These expansions create no ascents inside a block, since surrounding comparisons stay the same and the new pair descends.

#### The bijections.

Use $H,U,D$ for horizontal, up and down steps. Define $M$ and $Q$ recursively by the following table; child permutations are standardized. $$\begin{array}{c|l|l}
 \text{root case}&M(\pi)&Q(\pi)\\ \hline
 \pi=\varnothing & H & \varnothing\\
 L=\varnothing,\ \pi\ne\varnothing & HM(R) & UDQ(R)\\
 L\ne\varnothing,\ R=\varnothing & UM(L')D & UUDDQ(L')\\
 L\ne\varnothing,\ R\ne\varnothing & UM(L')DM(R') & UUDQ(L')UDDQ(R')
\end{array}$$ To invert $M$, first distinguish the path $H$, those beginning with $H$ and longer than one step, and those beginning with $U$. In the last case, the first return to height zero gives a nonempty inside path (peaks are forbidden) and an empty or nonempty suffix. These are precisely the third and fourth cases.

For $Q$, write the first return of a nonempty Dyck path as $UPD$, with the rest of the path after it. The triple restrictions force a nonempty $P$ to start with a single $U$ and end with a single $D$. Hence $P$ is either empty, $UD$, or $UD\,Q_0\,UD$, where $Q_0$ is an arbitrary triple-free Dyck path. Conversely these possibilities all work, including $Q_0$ empty. The three cases recover the three nonempty rows uniquely. Thus the two recursions are bijections, with the stated length shifts. For instance, $132$ maps to $UHDH$ and $UUDUDD$.

In the last two rows the root adds the single ascent from the last left letter to $N$. These same rows add one $U$ in $M$, and one $UU$ and one $DD$ in $Q$. The other rows add none of these. This proves the claimed statistics. In particular, if $A(z,v)$ marks length and ascents, then $$A(z,v)=1+(z+vz^2)A(z,v)+vz^3 A(z,v)^2.$$ At $v=1$ this is the known count of (Avgustinovich, Kitaev, and Valyuzhenich 2013), not a new unrefined enumeration.

#### Related work.

The original paper supplies the maximal-letter decomposition and the equinumerosity; the path interpretations were also recorded by Deutsch in (The OEIS Foundation Inc., n.d.). The construction here matches the permutation split directly to two different path returns and preserves the ascent count. No result concerns permutations avoiding boxed $123$ alone.

# AI Usage

OpenAI matched the largest-letter split to the two path decompositions and proved the inverses and ascent correspondence. It also checked the maps by exact enumeration through length eight; the proof is not computational.

# AI Reviewers

A separate OpenAI reviewer checked the source question, both reversible path descriptions, and the ascent grammar.





Avgustinovich, Sergey, Sergey Kitaev, and Alexander Valyuzhenich. 2013. “Avoidance of Boxed Mesh Patterns on Permutations.” *Discrete Applied Mathematics* 161 (1–2): 43–51. <https://doi.org/10.1016/j.dam.2012.08.015>.





The OEIS Foundation Inc. n.d. “The on-Line Encyclopedia of Integer Sequences, Sequence A004148.” <https://oeis.org/A004148>.




