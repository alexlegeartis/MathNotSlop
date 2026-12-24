# The conjecture

Write $U_i,L_i$ for the upper and lower unit faces of column $i$ of a $2\times n$ map, $u_i,l_i$ for the two vertical ribs between columns $i,i+1$, and call the horizontal crease joining $U_i,L_i$ the spine crease in column $i$. A pre-spine consists of a pair $u_i,l_i$ with identical mountain–valley labels, as defined in (Nishat 2013, sec. 4.1.1).

**Theorem 1**. *If $n\ge6$, all the upper rib labels are identical, and the pre-spine ribs are exactly the pairs $u_i,l_i$ for $2\le i\le n-2$, then the map cannot be flat-folded with all creases folded according to their labels.*

This is precisely the conjecture after Figure 5.1 in (Nishat 2013, chap. 5, p. 61).

# Necessary layer constraints

All cells of any flat folding stack on one unit square because adjacent cells reflect across each grid crease. Their orientations alternate checkerboard-fashion. Number layers in the direction making $U_i<U_{i+1}$ hold exactly for odd $i$; the constant upper labels ensure this is possible, reversing all layer inequalities if needed. The lower faces have the opposite orientation. Consequently $L_i<L_{i+1}$ agrees with the upper inequality at the two end ribs $i=1,n-1$, and is opposite to it at all interior ribs.

At each interior grid vertex the Maekawa condition forces the two spinal labels to agree when the rib labels differ, and to differ when they agree. Failure of this condition already rules out a folding. Taking account of the alternating orientations, therefore, the truth value $b\in\{0,1\}$ of $U_i<L_i$ is constant for $2\le i\le n-1$, with its opposite at $i=1,n$. This covers both locally permissible spinal patterns.

All spine hinges fold to one side of the stacked square, and the upper and lower ribs both fold to the same one of the two perpendicular sides, depending on the parity of $i$. On any common side a pair of hinge intervals cannot interleave: layer endpoints with order $a<c<d<e$ cannot be joined by disjoint arcs from $a$ to $d$ and from $c$ to $e$ on that side. This is the necessary direction of the butterfly condition of (Nishat and Whitesides 2013, Theorem 3). We make no assumption of sufficiency for an abstract order.

# Three-column suffix states

After $t$ columns, encode the relative layer order of their last three columns by a word of length six, with digits $0,1$ for the upper/lower faces of the first of these columns, $2,3$ for the second, and $4,5$ for the third. To extend a word, insert digits $6,7$ in every pair of positions while preserving the order of the original six. For the resulting four-column window test all spine and rib inequalities and all noninterleaving constraints within the window. Discard failed words, then erase digits $0,1$ and subtract two from the remaining digits of each surviving word. This procedure forgets earlier constraints, and may retain extra words. But it cannot discard the suffix of a genuine order.

Initially test the $6!$ permutations of the first three columns, including the left-end flags (reversed spine in column 1 and matching lower/upper inequality for rib 1). The first extension still has the left-end flags. Later ordinary extensions have none. In a window of four columns formed by extending $t$ columns, the first column index is $t-2$, of the same parity as $t$. The local side names may be exchanged without affecting interleaving. Only when adding the final column apply the right-end flags, reversing its spine and imposing agreement of the last lower and upper rib inequalities.

The exact finite state calculations are shown below. The attached standalone checker enumerates just $6!$ initial words and at most $8\cdot7$ insertions per state; it computes each transition by sorted layer ranks and tests every pair of intervals sharing a side. The ordinary odd/even states repeat indefinitely. $$\begin{array}{c|l|l|l|l}
 b&S_3&S_4&S_{\mathrm{odd}\ t\ge5}&S_{\mathrm{even}\ t\ge6}\\ \hline
 0&013542&153240&351042&153240\\
 1&104235,\ 410235&
 \substack{201453,\ 240153,\\245013}&042351&240153
\end{array}$$ For transparency, the unique surviving ordinary four-column word from each of the repeating states is $$\begin{array}{c|cc}
b&\text{odd to even}&\text{even to odd}\\ \hline
0&37510462&15732640\\
1&04623751&26401573.
\end{array}$$ These words erase to the opposite-parity states in the displayed state table, and the exact checker verifies that no other transition survives.

For the terminal transition the directed inequalities alone leave three possible four-column words per state. In each row of the next table a single common pair of same-side interleaving hinges (specified by their two face digits) excludes all three: $$\begin{array}{c|c|lll|c}
 b&t&\multicolumn{3}{c|}{\text{possible terminal words}}&\text{hinges}\\ \hline
0&\mathrm{odd}&35104672&35104627&35104267&31,\ 57\\
1&\mathrm{odd}&04235761&04235716&04235176&02,\ 46\\
0&\mathrm{even}&67153240&61753240&16753240&64,\ 20\\
1&\mathrm{even}&76240153&72640153&27640153&75,\ 13
\end{array}$$ The terminal extension is therefore empty in both parities and both values of $b$. Since $n-1\ge5$, the terminal transition necessarily comes from one of these repeating states. This contradicts existence of a full layer order and proves the theorem for all $n$.

# Scope and priority

Nishat–Whitesides (Nishat and Whitesides 2013, Theorem 7) treat a different family with exactly two pre-spine folds and an additional spinal sign condition. The small-width enumerations credited to Justin in (Nishat 2013), and Morgan’s instance-wise algorithm (Morgan 2012), do not establish the all-width conjecture above as stated. Later simple-fold work concerns a more restrictive folding model. Targeted searches found no exact earlier resolution of the thesis conjecture. The proof rules out all static flat stacks meeting the assignment, not merely stacks reachable by a sequence of simple folds; it does not claim a general characterization of two-row folding or a complexity improvement.

# AI Usage

OpenAI Dot identified the thesis conjecture, derived the necessary layer constraints and suffix induction, constructed the exact finite transition certificate and checker, screened prior work, and drafted this note.

# AI Reviewers

An independent OpenAI reviewer passed the primary source scope, parity and spinal constraints, both terminal transitions, and finite induction. Verification is by an exact finite checker and mathematical induction, not a bounded-width numerical search. No formal proof-assistant verification is claimed.

## References

Morgan, Thomas. 2012. “Map Folding.” Master’s thesis, Massachusetts Institute of Technology. <https://erikdemaine.org/theses/tmorgan.pdf>.

Nishat, Rahnuma Islam. 2013. “Map Folding.” Master’s thesis, University of Victoria. <https://hdl.handle.net/1828/4565>.

Nishat, Rahnuma Islam, and Sue Whitesides. 2013. “Map Folding.” In *Proceedings of the 25th Canadian Conference on Computational Geometry*, 49–54. <https://www.cccg.ca/proceedings/2013/papers/paper_49.pdf>.

