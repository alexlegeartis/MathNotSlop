# Two Pattern Enumerations for Northeast Rectangular Posets (2018)

We prove two all-parameter formulas suggested by the numerical examples in Anderson, Egge, Riehl, Ryan, Steinke and Vaughan (2018). For the northeast rectangular order, avoidance of 4132 already forces avoidance of 123 and yields exactly $t^{s-1}$ extensions. For simultaneous avoidance of 1432 and 123, a four-state recurrence gives a rational generating function for every width $t$. We also give the inversion enumerator for the first family and clarify the brick-tiling comparison in the original examples.


## Question and scope
In Section 7, p. 215, Anderson et al.  ([Anderson et al. (2018)](https://doi.org/10.4310/joc.2018.v9.n1.a9)) ask for the enumeration of northeast rectangular linear extensions avoiding length-four patterns and combinations of forbidden patterns. They report the examples

$$

|NE_{s,t}(4132,123)|=t^{s-1}\quad(1\le s,t\le5)

$$

and, for $1\le s\le7$, a numerical match between $|NE_{s,3}(1432,123)|$ and OEIS A158869. We settle these two named enumeration instances for all positive $s,t$, not the entire open programme. The explicit examples are in the published 2018 text; the preprint first appeared in 2016. Defant's subsequent work  ([Defant (2019)](https://doi.org/10.23638/DMTCS-21-4-16)) settles other conjectures from the same paper.

Use coordinates $(r,c)$, $1\le r\le s$, $1\le c\le t$, with label $(r-1)t+c$. In the northeast order, larger coordinates precede smaller coordinates. In particular every row and column is read in decreasing coordinate order. The maximum of each row precedes every entry of every lower-numbered row. Write $m_r=(r-1)t+1$ for its minimum. Pattern avoidance here is ordinary subsequence avoidance.

## Avoiding 4132
**Theorem 1.** For all $s,t\ge1$,

$$

NE_{s,t}(4132)=NE_{s,t}(4132,123),\qquad
|NE_{s,t}(4132)|=t^{s-1}.

$$

Moreover, its inversion enumerator is

$$

q^{\binom{st}{2}-(s-1)(t-1)}
(1+q+\cdots+q^{t-1})^{s-1}.

$$


*Proof.* For $t=1$ the only extension is decreasing. Suppose $t\ge2$. In a $4132$-avoiding extension, before an entry $a$ of a row numbered below $r$ appears, all entries of row $r$ other than $m_r$ must already have appeared. Otherwise two remaining entries $b>c$ of row $r$, together with its already read maximum $d$, give the subsequence $d,a,b,c$ of type $4132$.

Furthermore, before an entry $a$ of row at most $r-2$ appears, $m_r$ must already have appeared. Otherwise the maximum $d$ of row $r$ precedes $a$, and the entries $b=m_r$, $c=m_{r-1}$ follow $a$ in that order by the first-column order. Again $d,a,b,c$ is a $4132$.

These conditions are sufficient: every entry of row $r$ has at most one larger entry later in the extension, namely possibly $m_{r+1}$. Hence neither $123$ nor $4132$ can occur.

Start by reading the $t-1$ nonminimum entries of row $s$ in decreasing order. Read the nonminimum entries of row $s-1$ in decreasing order, inserting $m_s$ in one of their $t$ gaps. Repeat downwards and finally append $m_1$. The conditions just proved and the column orders force exactly this construction, and every such choice respects all row and column orders. There are $t^{s-1}$ choices.

Relative to the decreasing permutation, moving $m_r$ past $j_r$ nonminimum entries of row $r-1$ removes exactly $j_r$ inversions; these are all removed inversions. Each $j_r$ ranges independently from $0$ to $t-1$. Summing the resulting weights proves the last formula. □

## Simultaneous avoidance of 1432 and 123
**Theorem 2.** Write $a_{s,t}=|NE_{s,t}(1432,123)|$. For $t\ge2$,

$$

\sum_{s\ge1}a_{s,t}z^s=
\frac{z(1-z)}{1-\binom{t+1}{2}z+\binom{t}{2}z^2}.

$$

For $t=1$, all the numbers are one.

*Proof.* Entries later and larger than a given entry of row $r$ belong exactly to higher-numbered rows. Thus avoidance of $123$ requires their relative order to be decreasing, and, under this requirement, avoidance of $1432$ is equivalent to there being at most two of them. Checking both conditions at the first entry of each row suffices, since later entries of that row see subsequences.

Process rows in order $s,s-1,\ldots,1$, cutting the extension just before each row maximum. Just before row $r$ begins, the previously begun rows have at most two outstanding entries. The row and column orders force precisely four possibilities:

$$

\begin{array}{c|l}
 A&\text{none}\\
 B&m_{r+1}\\
 C&\text{two smallest entries of row }r+1\\
 D&m_{r+2},m_{r+1}.
\end{array}

$$

Indeed an outstanding entry requires every corresponding intermediate-row column entry to be outstanding too, and outstanding entries within a row form a terminal segment. State $C$ is impossible for $t=2$. All outstanding higher entries must be read in their decreasing label order.

After reading the current maximum, let $m=t-1$ be the number of remaining current-row entries. Until the next row begins, read a prefix of a shuffle of the higher entries in their prescribed order and the current entries in decreasing order, leaving at most two entries in total. The current minimum must follow the higher minima, and in case $C$ the current second-smallest entry must follow the higher second-smallest entry. There are no other constraints. Conversely these local rules suffice globally: the higher entries left over at subsequent cuts always retain their prescribed relative order, and all column and row constraints are maintained.

For $t\ge3$, put $U=m(m+1)/2$, $V=m(m-1)/2$. The transition matrix, with incoming states as rows and outgoing states as columns in the order $A,B,C,D$, is

$$

M=\begin{pmatrix}
1&1&1&0\\
m&m&m-1&1\\
U-1&U-1&V&m-1\\
U&U&V&m
\end{pmatrix}.

$$

Here are the counts, including boundary gaps. In state $A$, one may leave zero, one or two of the current entries. In state $B$, finishing with $A$ or $B$ gives $m$ insertion gaps for the higher minimum, finishing with $C$ gives $m-1$, and finishing with $D$ leaves the higher and current minima untouched. In state $C$, finishing with $A$ or $B$ places two ordered higher entries among $m$ gaps, giving $U$ choices except for the choice placing both in the final gap, which violates the second-smallest constraint. Finishing with $C$ leaves $m-2$ current entries read, giving $V$ placements of the two higher entries; finishing with $D$ places only the higher second-smallest entry before the current second-smallest entry, giving $m-1$. In state $D$, the same placement counts hold without the second-smallest restriction, so the four entries are $U,U,V,m$. For $t=2$ the same rules give, in order $A,B,D$,

$$

M_2=\begin{pmatrix}1&1&0\\1&1&1\\1&1&1\end{pmatrix}.

$$


The first row starts with no higher entries, and all entries must have been read at the end. Hence $a_{s,t}=(M^s)_{A,A}$ (or $M_2$ if $t=2$). Include $a_{0,t}=1$. By direct expansion,

$$

D(z)=\det(I-zM)=1-\tfrac12(m+1)(m+2)z+\tfrac12m(m+1)z^2,

$$

and the $A,A$ cofactor is $D(z)+z-z^2$. Both identities also hold for $M_2$ with $m=1$. The $A,A$ entry of $(I-zM)^{-1}$ is the generating function including $s=0$. Subtracting one yields $(z-z^2)/D(z)$ as claimed. □

## The numerical and geometric comparison
At $t=3$ the second theorem gives $1,5,27,147,801,\ldots$, exactly the numerical recurrence of OEIS A158869, namely $u_n=6u_{n-1}-3u_{n-2}$ with $u_0=1$, $u_1=5$. The same numerical recurrence appears for three-dimensional bounded Catalan paths in Inagaki and Pramatarova  ([Inagaki and Pramatarova (2026)](https://ecajournal.haifa.ac.il/Volume2026/ECA2026_S2A14.pdf); Corollary 4.2); that recurrence is not a new numerical identity here.

There is a distinction between the numerical match and the brick interpretation stated on p. 215 of  ([Anderson et al. (2018)](https://doi.org/10.4310/joc.2018.v9.n1.a9)). The standard number $b_n$ of fixed-box, axis-aligned integer-grid tilings of a $2\times3\times2n$ box by $1\times2\times2$ bricks is $(1+4\cdot6^n)/5$, not A158869. For completeness, cut at every horizontal interface crossed by no brick. Each resulting primitive slab has even length by volume parity. If its first layer contains no flat $2\times2$ square, its six cells start spanning bricks; the three domino matchings of a $2\times3$ rectangle yield three slabs of length two. Otherwise a flat square leaves an end column, which starts one spanning brick; there are two end-column choices. The next layer's free square can close the slab, or start two spanning bricks in either domino matching of the square. In the latter case the following layer's remaining end column starts a single spanning brick, returning to the same situation two layers later. These transitions exhaust all possibilities. Thus there are five primitive slabs of length two, and $2^j$ of length $2j$ for $j\ge2$. Concatenation gives

$$

\sum_{n\ge0}b_nz^n=
\frac1{1-5z-\sum_{j\ge2}2^jz^j}
=\frac{1-2z}{(1-z)(1-6z)} .

$$

In particular the fixed-box tiling count at length four is $29$, whereas $a_{3,3}=27$. No quotient by spatial symmetries is intended. This companion corrects the literal fixed-box comparison, not the numerical sequence match.

## AI Usage
OpenAI Dot developed the combinatorial proof and prepared this note. Bibliographic and priority checks were conducted against the original published paper, later literature, and current mathematical result catalogues. They did not identify an earlier proof of these exact named formulas; this is not a guarantee of absolute priority.

## AI Reviewers
An independent OpenAI Dot research instance reviewed the exact primary statement, the two mathematical arguments, the transfer counts, the boundary cases and the brick comparison, and independently replayed small cases and the determinant calculation. No human peer review or formal kernel verification is claimed.



## References

- [Anderson et al. (2018)](https://doi.org/10.4310/joc.2018.v9.n1.a9)
- [Defant (2019)](https://doi.org/10.23638/DMTCS-21-4-16)
- [Inagaki and Pramatarova (2026)](https://ecajournal.haifa.ac.il/Volume2026/ECA2026_S2A14.pdf)
