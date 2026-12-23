# Original question

In (Claesson et al. 2011, sec. 8(1)), first posted in 2010, the authors asked: “Find a combinatorial proof for the formulas for $s_n^1(1342)$ and $s_n^1(2413)$ derived in Theorems 7.5 and 7.7.” Their counts, already proved by generating functions, are $$\binom{2n-2}{n-1}-\binom{2n-2}{n-5},
  \qquad 2C_n-2^{n-1},$$ respectively. Here $C_n=\binom{2n}{n}/(n+1)$, and a binomial coefficient with negative lower argument is zero.

Write $m=n-1$ for the number of visible letters, and $L\diamond R$ for the partial permutation. An occurrence using the hole is possible exactly when the three chosen visible letters have the order specified by the three corresponding pattern slots. The missing rank can always be inserted by relabeling the other letters. We use Dyck paths with semilength as size, and fixed classical bijections from $123$-, $231$- and $312$-avoiders to Dyck paths (Krattenthaler 2001). In particular, first return identifies a nonempty Dyck path with $U P D Q$, one unit of size and an ordered pair of Dyck paths. Write $A<B$ for the condition that all letters in $A$ are smaller than all letters in $B$.

# The $1342$ bijection

The four ways to use the hole give Observation 7.6 of (Claesson et al. 2011): $L$ avoids $123$, $R$ avoids $231$, the letters of $R$ above the minimum of $L$ increase, and any two letters of $L$ straddling a letter of $R$ decrease. The third condition is void when $L$ is empty. These tests also exclude occurrences without the hole: if at least three letters are left of it, use the initial $123$; if at least three are right of it, use the final $231$; in a two–two split the last two letters decrease above the left minimum.

If $R$ increases, its $k$ letters cut the values of $L$ into $k+1$ intervals. Those intervals occur in decreasing value order, each as an arbitrary $123$-avoiding block. Convert one block to a Dyck path. Pair each remaining block with one of the $k$ right letters in order, and use the pairs as successive primitive excursions $U P_i D$ of a second Dyck path. This is a reversible code by an ordered Dyck pair of total size $m$.

Otherwise let $b$ be the largest inversion bottom of $R$, and $a$ the next larger right value. The letters at least $a$ increase, and $a$ precedes $b$. No letter $a'>a$ precedes a later letter $y<a$, since $a,a',y$ would give $231$. Thus $$R=A\,a\,B\,a_k\cdots a_1,\qquad
 A<B<a<a_k<\cdots<a_1,$$ with $B\ne\varnothing$ containing $b$, and $A,B$ both avoiding $231$. The inequality $A<B$ follows by testing $x,a,y$ with $x\in A,y\in B$. Every left letter exceeds $b$, since otherwise the right inversion ending at $b$ lies above the left minimum. Consequently $L=B_1\cdots B_kDC$ is a decreasing sequence of $123$-avoiding blocks in the value gaps cut by $a_1,\ldots,a_k,a$. The $B_i$ precede their corresponding gaps’ lower endpoints $a_i$ in value order, and $a_k>D>a>C>B$ when the upper tail is present. For $k=0$ the upper bound on $D$ is absent. Conversely these rank intervals and block restrictions reconstruct an avoider: $R$ avoids $231$ and the three other tests hold. The $k$ pairs $(B_i,a_i)$ give one Dyck path as before. The blocks $A,C,D$ give three further paths; the nonempty $B$ gives two paths and one unit by first return; and $a$ contributes one unit. This code consists of six ordered Dyck paths and two units.

In the first case, an empty first path leaves one Dyck path; a nonempty first path splits into one unit and two paths, giving one unit and three paths in all. In the second case, an empty first path leaves two units and five paths; a nonempty first path gives three units and seven paths in all. Thus the four disjoint alternatives are exactly $h$ units and $2h+1$ ordered paths for $h=0,1,2,3$.

A bridge of length $2m$ with minimum $-h$ has the same code: cut its prefix at the first visits to $-1,\ldots,-h$, giving $h$ Dyck paths each followed by a down step. In the remaining suffix cut at the last exits from $-h,\ldots,-1$, giving $h$ Dyck paths each followed by an up step, then one final Dyck path. The $h$ pairs of extra steps are the $h$ units. Concatenation inverts the code. We obtain precisely the bridges of minimum at least $-3$. Reflecting the initial segment up to the first hit of $-4$ bijects the excluded bridges with paths from $-8$ to $0$. Their count is $\binom{2m}{m-4}$, proving the first formula.

# The $2413$ bijection

Here the four tests give Observation 7.8 of (Claesson et al. 2011): $L$ avoids $231$, $R$ avoids $312$, and on either side any two letters straddling an opposite-side value decrease. Again they exclude occurrences without the hole: use the appropriate triple if at least three letters are on one side, and in a two–two split the initial $2,4$ straddle the right-side $3$.

Color letters by their side in decreasing value order. The maximal same-color value runs on either side must occur in that order in the side word, by the straddling rule. All left runs except the lowest are internally decreasing: an increasing pair there followed by a lower left letter would give $231$. All right runs except the highest are decreasing by the opposite $312$ test. The lowest left run $A$ and highest right run $B$ are arbitrary avoiders of $231$ and $312$, respectively. These rules also suffice: across value runs the orders decrease, so a $231$ on the left or $312$ on the right would have to be in its exceptional run.

When all left letters exceed all right letters (including empty sides), the code is simply a Dyck pair, labeled $S$. Otherwise $B$ precedes $A$ in decreasing value order, and the value runs have the unique form $$L^i\,B\,(L^{a_1}R^{b_1})\cdots(L^{a_k}R^{b_k})\,A\,R^j
 \qquad(i,j\ge0,\quad a_s,b_s\ge1).$$ Here $B$ is a nonempty right run and $A$ a nonempty left run. Encode them as two nonempty Dyck paths. Encode the other lengths by the binary word $$R^j(L^{a_1}R^{b_1})\cdots(L^{a_k}R^{b_k})L^i.$$ The word is parsed by deleting its initial right run and final left run, both allowed to be empty. This gives reversible data of total size $m$: two nonempty Dyck paths and a binary word.

To place these data inside a second copy $I$ of all Dyck pairs, peel a pair while exactly one component is nonempty. Record which side it occupies, split the path as $U P D Q$, and replace the pair by $(P,Q)$. Stop when both paths are nonempty or both are empty. Reading the recorded bits backwards inverts peeling by wrapping the current $(P,Q)$ into $U P D Q$ on the recorded side. Thus the $I$-labeled pairs with a nonempty terminal pair are exactly the second case. The excluded pairs have an empty terminal pair and are indexed by binary words of length $m$. There are $C_{m+1}$ Dyck pairs of total size $m$, by first return. The two labels therefore give $2C_{m+1}-2^m$ avoiders, as claimed.

#### Related work.

The formulas and the two underlying block decompositions are (Claesson et al. 2011, Theorems 7.5, 7.7 and Observations 7.6, 7.8). That paper also gave a different bridge bijection for $1234$ in Theorem 7.9. Only the two combinatorial proofs requested in §8(1) are supplied here.

#### AI Usage.

OpenAI Dot developed the two Dyck-path codes, their inverses, and the proof based on the authors’ block decompositions.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, the bounded-depth bridge decomposition and reflection, and the reversible first-return peeling and binary subtraction.





Claesson, Anders, Vít Jelínek, Eva Jelínková, and Sergey Kitaev. 2011. “Pattern Avoidance in Partial Permutations.” *Electronic Journal of Combinatorics* 18 (1): P25. <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p25>.





Krattenthaler, Christian. 2001. “Permutations with Restricted Patterns and Dyck Paths.” *Advances in Applied Mathematics* 27: 510–30. <https://arxiv.org/abs/math/0002200>.




