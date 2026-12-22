#### The question.

At the Sixteenth British Combinatorial Conference, Holroyd and Leng (Cameron 1999, DM323) considered a plane graph with triangular bounded faces whose vertices are partitioned into $V_0,\dots,V_n$. The layer $V_0$ is one vertex, every later layer induces a cycle, and edges join vertices in the same or consecutive layers. They asked whether, without using the Four-Colour Theorem, one could find a proper four-colouring with at most three colours on each layer. We show that this extra condition need not hold at all.

#### The graph.

Take successive layers $\{z\}$, $A=(a_0,a_1,a_2)$, $B=(b_0,b_1,b_2,b_3,b_4)$, and $C=(c_0,c_1,c_2)$. The last three layers are cycles in the indicated orders. The vertex $z$ is adjacent to all of $A$. The remaining edges, listed by neighbours in the preceding layer, are $$\begin{array}{c|ccccc}
 \text{vertex}&b_0&b_1&b_2&b_3&b_4\\ \hline
 \text{neighbours in }A& a_0,a_1&a_1,a_2&a_2,a_0&a_0&a_0
\end{array}$$ $$\begin{array}{c|ccc}
 \text{vertex}&c_0&c_1&c_2\\ \hline
 \text{neighbours in }B& b_0,b_1,b_4&b_1,b_2,b_3&b_3,b_4 .
\end{array}$$

Here is a plane embedding. Fill the disk inside $A$ with the three triangles incident to $z$. For the annuli $A,B$ and $B,C$, use respectively the step words $01010111$ and $01001010$. A word starts at the cross edge with both indices zero; a $0$ advances the cyclic index on the inner ring and a $1$ advances the cyclic index on the outer ring. Each step adds the triangle between the old and new cross edges. In a lifted strip the two boundary lines carry their respective cyclic vertices periodically; the cross edges go forward in both boundary orders and do not cross. Identifying the strip periodically gives the annulus. In each word no cross edge repeats before the end returns to the start. The cross edges are exactly those in the displayed tables. Thus $C$ is the unbounded face, all bounded faces are triangular, and the layers have precisely the required adjacencies.

#### Why the middle cycle must use four colours.

Relabel any proposed colouring so that $a_0,a_1,a_2$ have colours $1,2,3$ in order. The lists on $b_0,\ldots,b_4$ are now $34,14,24,234,234$, using concatenation to denote a set of colours. If the pentagon $B$ uses at most three colours, it uses exactly three. If the missing colour is $4$, $2$, or $3$, the cycle and its lists force respectively $31232$, $31434$, or $41242$. If the missing colour is $1$, the first three entries are $342$ and the last two are $(3,2),(3,4),(4,2)$. The resulting lists on $C$ are $$\begin{array}{c|ccc}
 (b_0,b_1,b_2,b_3,b_4)&c_0&c_1&c_2\\ \hline
 31232&4&4&14\\
 31434&2&2&12\\
 34232&1&1&14\\
 34234&12&1&12\\
 34242&1&13&13\\
 41242&3&3&13
\end{array}$$ In each row two singleton lists agree or the union contains only two colours. Neither allows the three distinct colours needed on a triangle. This proves the claimed obstruction. For comparison, an ordinary proper four-colouring is $z=4$, $A=123$, $B=31234$, $C=241$.

#### Allowing the partition to change.

Add an outer triangle $D=(d_0,d_1,d_2)$, with $d_i$ adjacent to $c_i,c_{i+1}$ (indices modulo $3$). This is the annulus with word $010101$; the ordinary colouring extends by $D=124$.

We verify that the only admissible layer partition of this 15-vertex graph is the one rooted at $z$. For any candidate root $r$, its neighbour set has the cycle given by its link in the spherical triangulation (including the outer face). The first layer must contain this set. Since that layer induces a cycle, it is exactly $N(r)$. More generally, if all earlier layers are the corresponding distance shells around $r$, the next distance shell is contained in the next layer: its vertices have neighbours in the preceding layer. If the shell has a cycle, it equals that layer. If instead a shell has a vertex with three neighbours in the shell, it cannot be in a cycle layer.

For $d_1,d_2$ the second shells are cycles in the orders $(b_1,b_2,b_3,b_4,c_0)$ and $(b_1,b_0,b_4,b_3,c_1)$, respectively. In the following table, $j$ is a shell reached by the preceding argument, $v$ is in that shell, and the last entry gives three neighbours of $v$ in the same shell. Every listed root is therefore excluded. $$\begin{array}{c|c|c|c||c|c|c|c}
r&j&v&\text{neighbours}&r&j&v&\text{neighbours}\\ \hline
a_0&1&a_1&a_2,z,b_0& b_4&2&b_2&b_1,a_2,c_1\\
a_1&1&a_0&a_2,z,b_0& c_0&1&c_1&c_2,b_1,d_0\\
a_2&1&a_1&a_0,z,b_1& c_1&1&c_0&c_2,b_1,d_0\\
b_0&2&b_2&b_3,a_2,c_1& c_2&1&c_1&c_0,b_3,d_1\\
b_1&2&b_4&b_3,a_0,c_2& d_0&2&b_4&b_3,b_0,c_2\\
b_2&2&b_0&b_4,a_1,c_0& d_1&3&a_1&a_0,a_2,b_0\\
b_3&2&b_1&b_0,a_1,a_2& d_2&3&a_0&a_1,a_2,b_2
\end{array}$$ The distance shells around $z$ are exactly the cycles $A,B,C,D$, so they are forced. The same obstruction on $A,B,C$ now applies even if the partition was not supplied.

# Related Work

The restriction is on the given layers, not just on the colourability of the graph. The original question appears in the conference problem list (Cameron 1999). Targeted searches did not locate an earlier answer to this particular layer restriction.

# AI Usage

An OpenAI Dot research lane represented each annulus by its cyclic step word, used finite exploration to find the two annuli, and verified the example by the elementary missing-colour cases above. The proof does not depend on running a search.

# AI Reviewers

An independent OpenAI Dot research lane checked the exact original scope, the annulus embeddings and all rows of the list table. It found the additional outer triangle and independently checked uniqueness of the layer partition by enumerating all induced cycles, before the distance-shell proof was written. It then independently re-derived the hand proof, replaying all fourteen degree-three witnesses and the two cycle shells.





Cameron, Peter J., ed. 1999. “Problems from the Sixteenth British Combinatorial Conference.” Discrete Mathematics 197/198, 799–812. <https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=33>.




