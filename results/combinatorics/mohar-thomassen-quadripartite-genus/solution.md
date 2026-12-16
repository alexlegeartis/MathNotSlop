# A computer-free proof of the genus bound for $K_{3,3,3,3}$ (2001 question)

Posted by Alexey Kravatskiy · 16 December 2026

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

We prove without a computer that the complete four-partite graph $K_{3,3,3,3}$ has no orientable triangular embedding. This supplies the self-contained argument requested by Mohar and Thomassen for Jungerman's previously computed genus bound. We sign the faces by their projection to the boundary of a tetrahedron. A vertex with faces of only one sign gives a cycle-square reduction. When every vertex sees both signs, the parity of its link gives the obstruction.

## Introduction

Write $g(G)$ for the minimum orientable genus of a graph $G$. Mohar and Thomassen ask for a self-contained proof of $g(K_{3,3,3,3})>4$ in [their list of problems](https://users.fmf.uni-lj.si/mohar/Book/BookProblems.html). We prove that bound by examining the directed links of a putative orientable triangulation. The finite tables concern local matchings: for example, (7) is indexed by six starts of a three-edge path and its two internal vertices, and (10) by the arrow shapes obtained from link parity.

### Theorem 1

The orientable genus of $K_{3,3,3,3}$ is greater than four.

## Related Work

Mohar and Thomassen discuss $K_{3,3,3,3}$ in [*Graphs on Surfaces*](https://www.press.jhu.edu/books/title/1675/graphs-surfaces), Section 4.4, p. 121. Their accompanying [list of problems](https://users.fmf.uni-lj.si/mohar/Book/BookProblems.html) formulates the self-contained-proof question, unnumbered and immediately before the distinct Problem 4.4.10. The lower bound is due to [Jungerman](https://doi.org/10.1016/0095-8956(75)90083-0); the list specifies that the existing lower bound was obtained by computer. The book also records [White’s genus-five embedding](https://shop.elsevier.com/books/graphs-groups-and-surfaces/white/978-0-444-87643-0), second edition, Example 3, p. 169. Thus the numerical genus was already known. [Su and Tang](https://doi.org/10.1142/S1793830925500752) classify genera zero, one and two for complete multipartite graphs (online 2025, journal issue 2026), not the genus-four exclusion here.

## Signed faces and short links

The graph has 12 vertices and 54 edges. A minimum-genus orientable embedding may be taken cellular: take a regular neighborhood and cap its boundary circles by discs. All its facial walks have length at least three, since the graph is simple and has no degree-one vertices. Euler's formula and the inequality $3f\leq 108$ give $g\geq4$. If $g=4$, then $f=36$ and every face is triangular. Thus it suffices to rule out an orientable triangular embedding. We assume one exists throughout the proof.

Call the four partite classes colors. Give the boundary of an abstract tetrahedron an orientation and identify its vertices with the colors. Give each face of the embedding sign $+$ or $-$ according to whether its orientation agrees with the orientation of the corresponding tetrahedron face. A face type is its set of three colors. Counting the two incident faces at each of the nine edges between any given pair of colors shows that the two types using that pair have 18 faces in total. Consequently each type has nine faces. For a fixed actual edge, the two types give opposite edge directions at the same sign. Hence it is used either in the two types with the same sign, or twice in one type with opposite signs. Summing the two directed edge counts over a color pair shows that the two types have the same number of negative faces. Write $m$ for this common number; reversing the orientation makes $0\leq m\leq 4$.

At a vertex $v$, the directed link is the cyclic permutation of its nine neighbors determined by the oriented triangles at $v$. We take the link direction from the induced orientation of the small boundary circle around $v$. Among its three neighboring colors, each arc progresses in one of the two cyclic directions, determined by the face sign. The link visits each color three times. Hence each unordered pair of colors has three transitions, by counting the incidences at the three colors. Flow balance then gives the same number $p_v$ of negative arcs for each of the three negative color transitions. In each class the three values $p_v$ sum to $m$. We call their sorted list the *profile* of the class and call $v$ *pure* if $p_v=0$ or $3$. A proper subset of the link arcs cannot contain a cycle.

For each type $T$, let $N_T$ and $P_T$ denote its negative and positive triples. Neither table repeats a pair of actual vertices, since a repeat would use the same directed edge twice. The tables do not share a triple: two faces with the same triple would close a link on just two neighbors. If types $T,T'$ share a color pair, then for each actual pair $e$ of these colors
$
\tag{1}
 {\boldsymbol 1}_{e\in P_T}+{\boldsymbol 1}_{e\in N_{T'}}=1 .
$
Here membership means occurrence as a pair in a triple.

### Lemma 2. Parity of a link

At a vertex with $p_v=1$ or $2$, complete each of the three two-edge matchings of the majority sign between two neighboring colors to a bijection of their three labels. The sign of the full link permutation is the product of the three completed matching signs.

**Proof.** The completed matchings send entire color classes cyclically to one another. The permutation of the three color blocks has even sign. To obtain the actual link, delete the three added arcs and use the three minority arcs. They have the same source and target sets, and the reassignment of targets is a 3-cycle: their color direction is the reverse of that of the added arcs. This preserves the permutation sign.
$\square$

### Lemma 3

There is no such embedding with $m=0,1,$ or $2$.

**Proof.** For $m=0$ every face type is a Latin square: for each pair there is exactly one face of that type. Name the classes $A,B,C,D$ and relabel the first three so that the $ABC$ faces satisfy $a+b+c=0$ in $\mathbb F_3$. Every Latin square of order three can be put into this form by permuting rows, columns, and symbols (after normalizing its first row and column, the remaining entries are forced). Every permutation of three field elements is affine. Thus any such square, on fixed field labels, is an affine expression in its two inputs with both coefficients nonzero.

Delete $D$. Its three vertices give three Hamiltonian facial walks on $A\cup B\cup C$. At each remaining vertex the triangular corners and the corners from these walks give disjoint matchings between its two neighboring classes. Indeed, the full link advances in a single cyclic color direction, and deleting its $D$-neighbors replaces each skipped two-edge passage by one corner. If $d_{AB},d_{BC},d_{CA}$ are the labels of the Hamiltonian walks on edges of the three indicated kinds, they are also Latin squares. At $a$, the matching on $b,c$ given by $d_{AB}(a,b)=d_{CA}(c,a)$ has no pair in common with $c=-a-b$. More explicitly, writing $d_{AB}=ua+vb+w$ and $d_{CA}=tc+sa+z$, disjointness for all $a,b$ forces $v/t=(u-s)/t=-1$ and $w\ne z$. As $u,s\ne0$, this says $s=-u$, $v=-u$, $t=u$. Applying the same condition at $b$ and at $c$ gives
$$
d_{AB}=u(a-b)+w,\qquad d_{BC}=u(b-c)+W,\qquad d_{CA}=u(c-a)+z
$$
with $w,W,z$ pairwise distinct. They sum to zero. A walk with a fixed $d$ must then return to its starting $a$ after one passage through the three colors, rather than visiting all nine vertices.

If $m=1$, each class has exactly one vertex with $p_v=1$. The four negative triangles on those four vertices give a 3-cycle in a link.

Suppose $m=2$. A vertex with $p_v=2$ would have six negative arcs on at most six neighbors, since each class has at most two vertices with any negative incidences. Thus each class has marked labels $0,1$ of count one and an unmarked label $2$. In each face type the two negative triples are a matching of the two marked labels. Put a disagreement on a color pair when its two matchings differ. The number of disagreements is even: on each face type the three equality/inequality bits sum to zero. No class is isolated in the disagreement graph; either marked vertex of such a class would have a negative link triangle. Thus the graph is a perfect matching, a 4-cycle, a triangle with a pendant edge, or $K_4$.

On a face type with at least two disagreements, put its negative triples in the form $000,111$. Each disagreeing marked pair on the diagonal needs a second triple, and the third label must be $2$: the other marked choice would use an off-diagonal pair at another disagreement. If there are three disagreements this forces the six additional triples with exactly one $2$, leaving $222$. If there are two, take them to be $AB,AC$. The four additional triples are $002,112,020,121$; the remaining triples have first label 2, and the unused $BC$ pairs are $01,10,22$, again forcing $222$. In each of the three disagreement graphs other than a matching, at least three types have two or more disagreements. Their $222$'s give a link triangle on the unmarked labels.

For a disagreement matching, take it to be $AB,CD$. By relabeling the marked vertices the negative tables are
$$
ABC:000,111;\quad ABD:010,101;\quad ACD:000,111;\quad BCD:001,110.
$$
For one disagreement in the first pair, with diagonal negative triples, the possible complete (unsigned) tables are
$$
\begin{array}{c|lllllllll}
0&000&002&021&111&112&120&201&210&222\\
1&000&001&022&111&112&120&202&210&221\\
2&000&002&021&110&111&122&201&212&220 .
\end{array}
$$
Indeed, the second triples on $00$ and $11$ in the first pair have third coordinates $(2,2),(1,2),(2,0)$, or $(1,0)$. In the last case the pairs $20,21$ in the first two coordinates would both require third coordinate 2, repeating the first--third pair $22$. In the other cases the remaining entries over $02,12,20,21$ are forced by the still-unused first--third and second--third pairs at marked labels, and then the entry over $22$ is forced. To use these tables in $ABD$, interchange its second marked labels; in $ACD$, reorder coordinates $(x,y,z)\mapsto(z,x,y)$; and in $BCD$ apply that reorder and interchange the final marked labels.

At an unmarked vertex, the three link matchings between colors must compose to an even permutation. With all four choices 0 the parities of the local matchings are as follows, with $1$ denoting odd:
$$
\begin{array}{c|cccc}
 &A&B&C&D\\\hline
ABC&1&1&0&-\\
ABD&0&1&-&1\\
ACD&0&-&1&1\\
BCD&-&1&0&1
\end{array}
$$
Either nonzero choice reverses the three displayed entries for that face. This follows from the table: before relabeling, at the two endpoints of the disagreement a transposition becomes a 3-cycle, and at the third vertex the identity becomes a transposition. Thus every class must meet an odd number of nonzero choices. Subtracting two such counts modulo two shows that all four choices have the same zero/nonzero status, so all are nonzero. The first three tables now already give the following link triangles. The first column gives the choices in $ABC,ABD,ACD$, and the last gives the ordered labels in $B,C,D$.
$$
\begin{array}{c|c|c@{\qquad}c|c|c}
111&A_1&200&211&A_0&212\\
121&A_0&221&221&A_1&222\\
112&A_0&222&212&A_1&220\\
122&A_1&202&222&A_0&211
\end{array}
$$
Each entry reads the three edges of a link from the three tables above. This excludes $m=2$.
$\square$

## The reduction at a pure vertex

### Lemma 4

At a positive pure vertex, label its nine neighbors by $\mathbb Z/9\mathbb Z$ so that their colors are the residues modulo three and its directed link goes by steps $+4$. On its three neighboring classes the negative triangles are then triples
$$
T_i=\{i,i+1,i+2\},
$$
with no two consecutive starts $i$. The remaining edges of $C_9^2$, after removing these triangles, are exactly the positive link arcs, disregarding direction, at the other two vertices of the pure vertex's class.

**Proof.** Start with the cyclic order of the pure link and multiply position labels by four. Positivity makes the colors advance cyclically. The edges between different colors other than those in its link are precisely those at cyclic distances 1 and 2 in the new labels, the edges of $C_9^2$. The only triples spanning three such edges are the $T_i$: the three cyclic gaps cannot include 1 in the original link order or 3 between two vertices of the same color, so in the original order their gaps have sizes $2,2,5$. Two of the $T_i$ share a pair precisely for consecutive starts. Equation (1) says both that negative triangles cannot use the pure link edges and that every edge outside the pure link not in those negative triangles is used in exactly one positive link arc at one of the other two vertices.
$\square$

This lemma also excludes $p_v=3$ when $m\leq4$. Reversing signs would make $v$ positive pure and give $9-m\geq5$ negative triples of the opposite type. A 9-cycle has no independent set of five starts.

For $m=3$, the independent sets have cyclic gap multisets $(2,2,5),(2,3,4),(3,3,3)$. The dihedral symmetries allow starts $024,025,036$, respectively; any permutation of three gaps is a cyclic permutation or reverses their cyclic order. We use $i\to j$ for an arc, and write strings such as $07$ for $0\to7$ when the cyclic color direction specifies the orientation. In the displays below, the positive direction is the increase of color by one modulo three, and the negative direction is its reverse. The counts of $T_i$ at its vertices give profiles:
$$
\begin{array}{c|c|c}
\text{starts}&\text{profiles of the three neighboring classes}&
\text{remaining positive arcs }H\\\hline
024&210,\ 111,\ 210&07,\ 80,\ 31,\ 18,\ 53,\ 75,\ 67,\ 86,\ 78\\
025&111,\ 111,\ 210&07,\ 80,\ 31,\ 18,\ 53,\ 45,\ 64,\ 86,\ 78\\
036&111,\ 111,\ 111&07,\ 80,\ 31,\ 18,\ 23,\ 42,\ 64,\ 56,\ 75
\end{array}
$$
For instance $025$ gives negative triples $012,234,567$; deleting their nine edges from $C_9^2$ gives the displayed $H$. The other two rows follow by the same deletion. The pure class has profile $210$.

### Lemma 5

If $m=3$, no vertex is pure.

**Proof.** We treat the three rows.

*Three classes of profile $210$.*
Call these classes $A,B,C$ with count-2 vertices labeled 0, count-1 vertices labeled 1, and pure vertices labeled 2. On any pair among these classes the negative pair matrix is necessarily $00,01,10$. Thus $N_{ABC}=001,010,100$. Relabel $D$ so $N_{ABD}=000,011,102$. The $D$-assignments to the pairs $00,01,10$ in $ACD,BCD$ are permutations $s,t$. A 3-cycle in the negative link at $A_0$ is avoided only if $s_1\ne0,s_0\ne1$. If $s_2=2$, its six negative arcs have only six available neighbors, also impossible. The analogous constraints at $B_0$ are $t_1\ne0,t_0\ne2,t_2\ne1$. At $C_0$ they are $s_0\ne t_2,s_2\ne t_0,s_1\ne t_1$. The first two sets restrict $s$ to $021,210$ and $t$ to $012,120$; the third leaves $(021,012),(210,120)$. The first has a negative link triangle at $D_0$. In the second, the positive $ABC$ table is $022,112,121,202,211,220$, and the other tables are
$$
\begin{array}{c|l|l}
&0&1\\\hline
ABD&020,111,122,200,212,221&020,112,121,200,211,222\\
ACD&022,110,121,202,211,220&022,111,120,202,210,221\\
BCD&021,110,122,201,212,220&021,112,120,201,210,222 .
\end{array}
$$
To obtain the table, for each fixed first label pair its allowed second and third labels from (1); the label of count 2 has only one choice, the label of count 1 at most two, and the pure label must use the three still-unused second--third pairs. If $ACD$ uses option 0, $A_2$ has a positive link triangle on $B_0,C_2,D_0$. If $ACD$ uses 1 and $BCD$ uses 0, $B_2$ has a positive link triangle on $A_0,C_2,D_0$. If both use 1, $C_2$ has a positive link triangle on $A_0,B_2,D_2$.

*Two classes of profile $210$.*
Use the labels of Lemma 4, with the pure vertex $a_2$, the count-2 vertex $a_0$, and the count-1 vertex $a_1$ in its class. Use $B,C,D$ for the residue classes $0,1,2$, respectively. With starts $025$, vertex 8 is the other pure vertex. At 8 the two pure-star edges from $a_2$ lead to 3 and 4. The positive $BCD$ triples through 8 give a matching between $B$ and $C$. It cannot contain $34$, which closes a link triangle at 8 with $a_2$. It cannot contain $37$, which closes a link triangle at 3 with $a_2$ (the pure link also contains $37$); nor $04$, which closes one at 4. Therefore those $BCD$ triples are $318,648,078$. In order not to close a link at 8 through $078$ and one of $a_0,a_1$, the $H$-arcs there must be paired as $18,80$ and $78,86$, one pair at each vertex.

The $B$-to-$C$ arcs of $H$ are $07,31,64$, exactly the pairs already used by those three $BCD$ triples. On $BC$ the negative arcs from $a_0,a_1$ together are a perfect matching, since both classes have profile $111$. The complement of $07,31,64$ consists of the two matchings $01,34,67$ and $04,37,61$. In the link of $a_1$, the unique negative arc on this pair is $10$ or $76$: its source is the missing positive source in $C$, and its target is the missing positive target in $B$. Thus the first matching is negative and the second is the remaining positive $BC$-matching in $BCD$. If $bc$ is the positive $B$-to-$C$ arc of $a_0$, the other two negative arcs at $a_1$ are $2\to c$ and $b\to 2$, by the same missing-source and missing-target rule. Vertex 2 has exactly one positive $BCD$ triangle. Its pair in the matching $04,37,61$ cannot meet $b$ or $c$, so this pair is forced; the other two go with 5. We have now forced all the positive $BCD$ triples and hence all the negative arcs of $a_0$, by taking their pair complements and deleting the three arcs at $a_1$. The resulting walks at $a_0$ are
$$
\begin{array}{c|c|c|l}
bc&\text{other positive arcs at }a_0&\text{positive pair at }2&
        \text{cycles at }a_0\\\hline
07&18,\ 80&61&076518,\ 243\\
07&78,\ 86&61&078651,\ 243\\
31&18,\ 80&04&054318,\ 276\\
31&78,\ 86&04&05431,\ 2786\\
64&18,\ 80&37&0218,\ 35764\\
64&78,\ 86&37&021,\ 357864
\end{array}
$$
Thus $a_0$'s link cannot be a 9-cycle.

*One class of profile $210$.*
For starts $036$, the arcs $H$ form a directed 9-cycle. Use $a_0,a_1,a_2$ as above. The combined negative arcs from $a_0,a_1$ form a permutation $M$ of the nine labels, since each neighboring class has profile $111$. The two links distribute the arcs of $H$ and $M$ between two layers. Starting with $H$ in the first layer and $M$ in the second, this redistribution is a swap at each source whose $H$-arc changes layers, followed by a swap at each corresponding $H$-target. The two swap counts are equal, so the product of the two link signs is $\operatorname{sgn}(H)\operatorname{sgn}(M)$. Both links would have even sign, as does $H$. Thus $M$ has even sign.

We use the following small fact about three missing perfect matchings between three classes of size three. Normalize the missing $AB$ and $AC$ matchings to the identity and write $\sigma$ for the missing $BC$ permutation. A triangle decomposition of the three pair complements must, at a fixed $a$, join the other two labels either identically or by their transposition. If $\sigma$ is a 3-cycle, all three diagonal $BC$ pairs must occur, which is impossible since a slice contributes either zero or two. If $\sigma$ is the identity, all slices must transpose. If $\sigma$ transposes two labels, precisely the slice at its fixed label is identical: that is the only slice in which the two permitted diagonal pairs can both occur. In the other slices the matching must transpose. In particular the completion, when possible, is unique. We will use this fact again.

Apply this to $P_{BCD}$, whose missing pair matchings are $M$. Since $M$ follows the three colors cyclically in the negative direction, a 9-cycle in $M$ would give 3-cycle holonomy, the forbidden case just proved. Its even sign consequently forces three disjoint triangles. Each must use a negative arc of $a_1$, since otherwise it would be a closed negative triangle in the link at $a_0$. As $a_1$ has exactly three negative arcs, they must have disjoint endpoints.

Index the directed $H$-cycle as $B_i,C_i,D_i,B_{i+1}$, with indices modulo three. The arcs chosen for $a_0$ are $B_r\to C_r,C_s\to D_s,D_t\to B_{t+1}$. The negative arcs at $a_1$ go from these three sources to the three targets by the cyclic reassignment $B_r\to D_s,C_s\to B_{t+1},D_t\to C_r$. Cutting the three arcs in $H$ and reconnecting by that reassignment gives one cycle only if the three cut arcs occur in the displayed order along $H$; in the reverse order each of the three intervening paths closes separately. After rotating so $r=0$, the order requires $s\leq t$. Disjoint endpoints require $s\ne0,s\ne t,t+1\ne0$, inconsistent with $0<s<t\leq2$. This completes the proof.
$\square$

### Lemma 6

There is no such embedding with $m=3$.

**Proof.** By Lemma 5 we are left with four profiles $111$. In each $N_T$, the three pair matchings are bijections and their cyclic product is the identity. For each $P_T$, call the product of its three missing bijections its holonomy; the preceding completion fact allows only the identity and a transposition. In the latter case the three missing bijections have one common closed triple, the triple corresponding to the fixed point of the holonomy. Call that triple special.

For a positive slice at a vertex, the completed matching of Lemma 2 has sign minus the product of its two adjacent missing-bijection signs, except at a vertex of the special triple of that face, where it has the opposite sign. To see this, transport the labels along the two adjacent missing bijections and apply the identity-or-transposition slice rule in the preceding proof. The completed permutation on the three transported labels is the transposition of the other two labels except at the fixed slice of a transposition holonomy, where it is the identity.

Mark a color edge with a bit $q_{ij}=1$ when its two negative matchings have opposite signs. The sum of its six bits modulo two is zero, because the three signs of each of the four negative face matchings multiply to one. The sign bit of a positive holonomy is the sum of $q$ on its three edges. In particular the number $t$ of special faces is even. For a vertex $v$ of color $i$ let $h_v$ count the special triples through $v$. The link parity is
$$
1+\sum_{j\ne i}q_{ij}+h_v\pmod2 .
$$
If all links are even, the three $h_v$'s of color $i$ must all be odd when the $q$-degree is even, and all even when that degree is odd. Consequently the number of special face types through $i$ is 3 in the first case, and 0 or 2 in the second. If $t=2$, some color meets exactly one special face. If $t=0$, every triangle sum of $q$ is zero, so $q$ is a cut of $K_4$. Indeed, fix a vertex and use the bits at its incident edges as vertex labels; the triangle equations give $q_{ij}$ as the differences of those labels. This cut has an even number of edges, hence is empty or a $2$-by-$2$ cut, both with even degrees. The number of special types through a color is then required to be 3, not 0. If $t=4$, the complement of $q$ is such an even cut, so all $q$-degrees are odd, also impossible.
$\square$

## Binary flags for the case $m=4$

We first record the local facts used in both remaining cases. A class of profile $211$ has a double label $0$ and two single labels $1,2$. In this section binary flag values $0,1$ mean the single labels $1,2$, respectively. A negative pair matrix between two profile-$211$ classes has only the forms
$$
X=\{01,02,10,20\},\qquad
 R(i,j)=\{00,i0,0j,\bar i\bar j\},\quad i,j\in\{1,2\}.
 \tag{5}
$$
Indeed one distinguishes whether $00$ occurs. In $R$, the flags are the single labels $i,j$ joined to the opposite double label; a bar interchanges the singles. For a face type and one of its colors with two flags, its disparity is the XOR (difference modulo two) of those two flags.

### Lemma 7. Local tables

The following rules describe the negative tables and the positive completions.
1. A negative table with no $X$ has all disparities equal. Call the type $I$ when they are one and $II$ when zero. In $I$ it contains $000$ and three single-zero triples; in $II$ it contains three double-zero triples and one all-single triple. A negative table with one $X$ has disparity one at its opposite color and is called type $III$. Two or three $X$'s are impossible.
2. Consider the three missing negative pair matrices for a positive table. With no $X$, at least two disparities must be one; call the completion *high* when all are one and *low* otherwise. With one $X$, the opposite disparity is zero. Two $X$'s are impossible. With three $X$'s, the positive table consists of $000$ and a Latin square on the single labels. In every allowed case other than three $X$'s the completion from the missing matrices is unique. It must additionally avoid the negative triples of its own face type.

**Proof.** In a negative table each double label occurs twice. If all three zero-zero pairs occur, either $000$ supplies all of them, or three double-zero triples supply them separately. In the first case the other three triples determine each other's opposite flags; in the second case the flags at each color agree. If one zero-zero pair is missing, the other two occur in distinct double-zero triples, through the common double vertex, and the remaining two triples use the other double labels separately. The two flags at the common vertex must differ, so both its singles occur. One or zero zero-zero pairs cannot accommodate the six double incidences in four triples.

In a positive table each double label occurs once. When none of the missing matrices is $X$, every double label has its single-zero triple forced by its two available single neighbors. At a given double label this triple would use a forbidden single-single pair exactly when the other two disparities are both zero. Thus at least two disparities are one. With one $X$, its zero-zero pair must occur, so its two double labels need the same available single neighbor at the opposite color. That says the opposite disparity is zero. With two $X$'s the two zero-zero pairs share a double label, forcing $000$ and hence the third zero-zero pair as well. For three $X$'s the remaining four triples are precisely a Latin square on two labels.

For completeness, the following normalized tables verify sufficiency and uniqueness in the other cases. With colors written $A,B,C$, normalize the flags at $A$ toward $B$, at $B$ toward $A$, and at $C$ toward $A$ to the single label 1. In type $III$ and in the one-$X$ positive table, write the color opposite $X$ first. In a low positive table write the zero-disparity color first. After these relabelings all remaining flags are prescribed. For the first three rows the pairs are the negative pairs; for the positive rows they are the pairs *missing* from the displayed triples.
$$
\begin{array}{c|l|c|c}
 &\text{normalized triples}&
 \text{completed sign bits at }0&
 \text{completed sign bits at }1,\ 2\\\hline
 N:I   &000,\ 011,\ 102,\ 220 &010&-\\
 N:II  &001,\ 010,\ 100,\ 222 &111&-\\
 N:III &001,\ 010,\ 102,\ 220 &101&-\\\hline
 P:\text{high}&022,\ 110,\ 121,\ 201,\ 212&-&010,\ 010\\
 P:\text{low}&022,\ 112,\ 121,\ 201,\ 210&-&100,\ 111\\
 P:\text{one }X&022,\ 112,\ 121,\ 200,\ 211&-&111,\ 011\\
 P:\text{three }X&000,\ 112,\ 121,\ 211,\ 222&-&111,\ 000
\end{array}
\tag{6}
$$
For the last row interchanging two singles of one color gives the other completion and reverses all three bits in each column. To check the positive rows with no $X$, first read off the three forced single-zero triples; the remaining pairs force the two all-single triples. In the one-$X$ row, the single-zero triple and the second triple at the single label appearing in the forced double-zero triple give opposite corners of the binary square on the endpoints of $X$. The remaining pairs and triples are then forced. The completed signs in (6) are obtained by completing the two-edge slice at the indicated vertex to a bijection: for example at $A_0$ in $N:III$ the two assignments are $0\mapsto1,1\mapsto0$, and at $A_1$ in the high positive row they are $1\mapsto0,2\mapsto1$. These have respectively odd and even completions.
$\square$

### Lemma 8

If $m=4$, no vertex is pure.

**Proof.** In Lemma 4 there is just one gap pattern for four starts: $2,2,2,3$. We take starts $0246$. The pure class has profile $220$; its other two vertices are $a,b$, both of count two. The three neighboring classes have profile $211$, with doubles $6,4,2$ in residue order. The negative triangles of their joint type are $012,234,456,678$. The positive arcs left for $a,b$ form the directed 6-cycle
$$
H=(0,7,5,3,1,8)
$$
on their six single vertices, in that order. Each of $a,b$ receives one positive arc of each color transition. Along $H$ the three arcs assigned to either vertex are either consecutive or alternating: they select one from each of the three opposite pairs of positions.

At each of $a,b$, each reverse color transition uses a negative matching between one double and one single at its source and target. Call its *parallel* option the one containing the double-double pair; the other option crosses double to single in both directions. At most one of $a,b$ can choose parallel on a given pair. The all-cross link is a 9-cycle. To check it, write $H=(s_0,s_1,\ldots,s_5)$ and let $d_i$ be the double of the color of $s_i$ for $i=0,1,2$. For the consecutive selection starting at $s_0$ the all-cross cycle is
$$
(s_0,s_1,s_2,s_3,d_2,s_4,d_0,s_5,d_1),
$$
and for selection of the arcs from $s_0,s_2,s_4$ it is
$$
(s_0,s_1,d_0,s_2,s_3,d_2,s_4,s_5,d_1).
$$
Rotating $H$ covers every selection. A change to parallel transposes two targets, so each vertex needs an even number of parallel choices. An alternating selection cannot use any parallel choice: on that pair it would add the reverse of its selected positive arc, giving a 2-cycle. Thus either both vertices use all-cross, or one of them, say $a$, uses two parallel choices on a consecutive selection and $b$ uses all-cross.

In the first case all three missing pair matrices of the positive $BCD$ table are $X$. Its all-single triangles are the two-label Latin choice in Lemma 7. The two complementary triples $015,378$ are in opposite Latin choices. The first, if positive, closes a link at 5 with the pure vertex, using its two pure arcs $51,50$; the second closes one at 3 via $37,38$. Therefore all-cross is impossible.

In the second case $X$ occurs on one pair, and the other two pairs have matrix $R$. At the opposite color its two flags are the single vertices used as the incoming and outgoing positive labels at $a$. Thus the equality required by Lemma 7 holds only at an internal vertex of its three-edge positive path. Write $H$ with starting index 0 at label 0 and let $i$ be the start of this path and $t=1,2$ the offset of its internal vertex opposite $X$. The remaining choices have the following short links or duplicate triples:
$$
\begin{array}{c|c|l@{\qquad}c|c|l}
i&t&\text{contradiction}&i&t&\text{contradiction}\\\hline
0&1&2:\{3,4,a\}&0&2&5:\{4,6,b\}\\
1&1&3:\{2,4,b\}&1&2&3:\{2,4,b\}\\
2&1&3:\{2,4,b\}&2&2&3:\{2,4,b\}\\
3&1&6:\{4,5,a\}&3&2&456\text{ repeated}\\
4&1&456\text{ repeated}&4&2&234\text{ repeated}\\
5&1&234\text{ repeated}&5&2&2:\{3,4,a\}
\end{array}
\tag{7}
$$
Here $v:\{\cdot\}$ specifies a 3-cycle in the link at $v$. The negative arcs in a reverse matching can be read directly: the source single is the one without a positive outgoing arc, and the target single is the one without a positive incoming arc. Parallel joins these two singles and separately the doubles; cross joins each single to the opposite double. For example, for $(i,t)=(0,1)$ the parallel choice on the $CD$ pair gives $2\to4$ at $a$, and crossing on the $DB$ pair gives $3\to2$. With the negative triangle $234$ these close the displayed link. All the link entries use the same two transitions at their indicated vertex. For the repeated triples, the double-double pair of the sole $X$ must be used in the positive table. The third label is the single other than the internal vertex at offset $t$, since the two flags there coincide with that internal vertex. This is $5$ for $(3,2),(4,1)$, giving $456$, and $3$ for $(4,2),(5,1)$, giving $234$. Both triples were already negative.
The two cases exhaust the possibilities at the two vertices of the pure class.
$\square$

## The fully mixed case $m=4$

### Lemma 9

There is no such embedding with $m=4$.

**Proof.** By Lemma 8 every class has profile $211$. Use color numbers $0,1,2,3$; a face type $F_\alpha$ omits color $\alpha$. All sign calculations below are in $\mathbb F_2$, with bit 1 denoting an odd permutation.

Whenever $N_{F_\alpha}$ is type $III$, draw an arrow $\alpha\to\beta$, where $\beta$ is the color opposite its $X$ pair within $F_\alpha$. Thus $P_{F_\beta}$ inherits that missing $X$ matrix. There is at most one arrow out of each color and the indegree is $0,1$, or $3$ by Lemma 7. For a positive face $F_\alpha$ and a color $i$ in it, write $\Delta_{i,\alpha}$ for the difference of the two completed sign bits at its two singles. Table (6) gives
$$
\begin{array}{c|l}
P_{F_\alpha}&\text{colors with }\Delta=1\\\hline
\text{high}&\varnothing\\
\text{low}&\text{the two colors other than the zero-disparity color}\\
\text{one }X&\text{the source of the unique incoming arrow}\\
\text{three }X&\text{all three colors in }F_\alpha .
\end{array}
\tag{8}
$$
A swap of labels at a neighboring color changes both bits equally, and a swap of the two singles at the given color exchanges the bits. Thus the differences listed in (8) do not depend on the normalization. By Lemma 2, for both single links of each color to be even its total $\Delta$ must be zero. In particular the number of $X$ arrows is even: the parity of the total number of $\Delta$'s is the number of indegrees one and three combined.

We describe explicitly how to recover flags from their disparities. Let $u^\alpha_{ij}$ denote the flag at color $i$ on the $ij$ pair of $N_{F_\alpha}$, omitting it for an $X$ pair. In $P_{F_\alpha}$ the missing flag on $ij$ is read from $u^\beta_{ij}$, where $\beta$ is the fourth color. Fix a color $i$ and write the other colors as $j,k,l$ in increasing order. Arrange its six possible flags around the hexagon
$$
u^j_{ik},\quad u^j_{il},\quad u^l_{ij},\quad u^l_{ik},
 \quad u^k_{il},\quad u^k_{ij}.
 \tag{9}
$$
The consecutive differences, including the last-to-first difference, are
$$
N_{F_j},\ P_{F_k},\ N_{F_l},\ P_{F_j},\ N_{F_k},\ P_{F_l}
$$
disparities at $i$. A missing flag removes that position and its incident differences. In a full hexagon the sum of the three negative disparities therefore equals the sum of the three positive disparities. In each remaining path, the flags are determined by one initial bit. To fix the gauge, order flags by the pair $(\alpha,j)$ in $u^\alpha_{ij}$. Set the least flag in the first component to zero by relabeling the two singles of color $i$, and propagate around (9). The least flags in any other components are free. Each completed slice sign below is now obtained from (6) by adding the two anchor flags in the *other* colors to its normalized bit. For a slice at a single, also use the corresponding column for that single after the anchor flip at its own color.

*At least one arrow.*
With two arrows their heads must be distinct, and the graph is a disjoint pair, a reciprocal pair, or a chain. The two $P$ types with no incoming arrow can be high or low. The former contributes no $\Delta$'s; the latter contributes a pair of colors, omitting its own index and the zero-disparity color. In $0\to1,2\to3$, the one-$X$ types give $\Delta$'s at 0 and 2. Both available types must be low, with the same zero-disparity color, 1 or 3; choose 1 by symmetry. For $0\leftrightarrow1$, exactly one must be low and its omitted color is the other available type index; take $F_2$ low, with zero at 3. For $0\to1\to2$, either both are low, with zeros at 3 in $F_0$ and at 1 in $F_3$, or $F_0$ is high and $F_3$ is low with zero at 2. These alternatives follow immediately by canceling the contributions at 0 and 1 in (8): if both are low their two marks must be 1 and 3, and a face cannot mark its own index.

With four arrows, four indegrees one would give one $\Delta$ at every color, from the four distinct sources. Otherwise there are three arrows toward one head 0, and a return arrow $0\to1$ after relabeling. The one-$X$ and three-$X$ types together contribute one $\Delta$ at every color. Thus $F_2,F_3$ must both be low with distinct zeros 0 and 1; choose 0 in $F_2$ by symmetry. These are all possibilities, since the only even positive arrow counts are two and four.

Let $\eta_\alpha=1$ if an arrow-free negative type $F_\alpha$ is $I$, and $\eta_\alpha=0$ if it is $II$. The intact hexagons in (9) impose the following restrictions. For a reciprocal pair, take color 0: the negative disparities sum to $1+\eta_2+\eta_3$, and the positive ones sum to zero, so $\eta_2+\eta_3=1$. For a chain, take color 1: the negative sum is $1+\eta_2+\eta_3$. The positive sum is 1 when both types are low and 0 when just one is low, so $\eta_2+\eta_3=0$ or $1$, respectively. The disjoint pair leaves the two indicators unrestricted.

Here is the double-link calculation. The second column gives the positive choices with no incoming arrow, writing a digit for a low type's zero-disparity color and $*$ for high. For each test color $i$, the three columns of triples are $(c;f,g)$ in increasing order of the face indices containing $i$: $c$ is the normalized bit at its double label in (6), and $f,g$ are the two other colors' anchor flags read along (9). Thus the corresponding completed bit is $c+f+g$. In the disjoint row write $u=\eta_1,v=\eta_3$. In the chain rows write $u=\eta_2$ and $x=u^1_{3,2}$, a free flag. In the reciprocal row write $u=\eta_2$.
$$
\begin{array}{c|l|c|c|c|c|c}
\text{arrows}&\text{positive choices}&i&
(c;f,g)&(c;f,g)&(c;f,g)&\text{link bit}\\\hline
1,2,3\to0,\ 0\to1&F_2:0,\ F_3:1&2
 &(0;0,0)&(0;0,1)&(1;1,0)&1\\
0\to1,\ 2\to3&F_0:1,\ F_2:1&1
 &(1;0,0)&(1;1+u,1+u+v)&(1;1+u,1+u+v)&1\\
0\leftrightarrow1&F_2:3,\ F_3:*&2
 &(0;0,0)&(0;0,0)&(u;0,0)&u\\
0\to1\to2&F_0:3,\ F_3:1&0
 &(0;1,x)&(1+u;0,x+u)&(1+u;1,1+u)&1\\
0\to1\to2&F_0:*,\ F_3:2&0
 &(0;0,x)&(1+u;1,x+1+u)&(u;1,1+u)&1
\end{array}
\tag{10}
$$
For example, in the disjoint row the two tested flags in $F_2$ are $u^2_{3,0}$ and $u^2_{0,3}$. Propagating from the least flags $u^0_{3,1}=0$ and $u^1_{0,2}=0$ along (9) gives $u^2_{3,0}=1+u$ and $u^2_{0,3}=1+u+v$. In the same row the two flags in $F_3$ are $u^3_{0,1}=1+u$ and $u^3_{2,0}=1+u+v$. This illustrates the only operation in (10): each step adds the prescribed $N$ or $P$ disparity. The entries include the arbitrary flag $x$, so the table does not select one completion of a broken hexagon.

An even link is possible in (10) only in the reciprocal row with $\eta_2=0,\eta_3=1$. In $F_3$ the first two negative anchor flags, $u^3_{0,1}$ and $u^3_{1,0}$, are both zero by (9). The third, $u^3_{2,0}$, is free, but the triple $220$ of the normalized $N:I$ row is unaffected by its flip. The positive high anchors in $F_3$ are $u^2_{0,1},u^2_{1,0},u^1_{2,0}$, all one by (9). Thus its normalized triple $110$ becomes $220$, repeating a negative face. This also excludes the reciprocal row.

*No arrows.*
Every hexagon in (9) is intact. Write $\tau_\alpha=1$ if $P_{F_\alpha}$ is high and $0$ if it is low, and keep $\eta_\alpha=1$ for negative type $I$. From (8), $\Delta$ at a color equals its positive disparity plus $\tau_\alpha$. From (9) the sum of the positive disparities at a color equals the sum of the corresponding $\eta_\alpha$'s. Even single links therefore give $\sum_{\alpha\ne i}(\tau_\alpha+\eta_\alpha)=0$ for every $i$. Subtracting these four equations shows that $\tau_\alpha+\eta_\alpha$ is constant, and then that the constant is zero.

Write $n=\sum_\alpha\eta_\alpha$ as an integer and $t=4-n$. Write $z_\alpha$ for the zero-disparity color of a low positive face (undefined for a high one), $b_i=1-\eta_i$, and $\gamma_i=\#\{\alpha:z_\alpha=i\}$. The difference parity at color $i$ gives
$$
t-b_i-\gamma_i=0\pmod2.
 \tag{11}
$$
For $j\ne i$, the two $ij$-flags at $i$ differ by
$$
x_{ij}:=u^k_{ij}+u^l_{ij}
 =\eta_j+\gamma_i+\boldsymbol 1_{z_j=i},
 \qquad\{i,j,k,l\}=\{0,1,2,3\}.
 \tag{12}
$$
For example, along (9) the two flags are connected by the negative disparity in $F_j$ and the positive disparities in $F_k,F_l$. The latter two sum to $\gamma_i+\boldsymbol 1_{z_j=i}$: each is 1 except at its marked zero. At a double label, the completed negative slice bit in a face with no $X$ is $1-\eta_\alpha$ plus the two flags directed toward that color, as is also clear from the $I$ and $II$ tables. Thus the double-link bit at color $i$ is
$$
3-(n-\eta_i)+\sum_{j\ne i}x_{ji}.
$$
Equations (11) and (12) give $\sum_{j\ne i}x_{ji}=\eta_i+t-\gamma_i+b_i=\eta_i$, so every double-link bit equals $1+n$ modulo two. This requires $n$ odd. Three negative types $I$ would already close a link triangle on the double labels using their $000$'s. Therefore $n=1$.

Put the unique $I$ at $F_3$. Then $\gamma_3$ is odd and $\gamma_0,\gamma_1,\gamma_2$ are even by (11). The three low faces $F_0,F_1,F_2$ neither mark their own index nor have additional marks. Hence, up to permuting $0,1,2$, their marks are $(3,3,3)$ or $(3,0,0)$. In the first case read the three completed positive bits for the single label 1 in color 0. In $F_1,F_2,F_3$ the normalized color orders in (6) are $(3,0,2),(3,0,1),(0,1,2)$, and their anchor triples from (9) are respectively $(0,1,0),(0,0,0),(1,1,1)$. Their bits are $1,0,0$, so the link is odd. In the second case the flag sequence (9) at color 3, with $j=0,k=1,l=2$, is $(0,0,1,1,1,1)$. In particular in each of $F_1,F_2$ the count-one label $2$ of color 3 is joined to the two double labels. This, together with the $000$ of $F_3$, closes the negative link triangle at the double of color 0 on the doubles of colors 1 and 2 and the single label 2 of color 3. Both cases are impossible.
$\square$

Lemmas 3, 6, and 9 exclude every value of $m$. This proves Theorem 1. With White's upper bound, the genus is five.

## AI Usage

The argument was developed with OpenAI Dot and its Astra 6.3 Max mathematics worker. Separate finite replays were used as discovery and validation aids. The proof relies only on the deductions and tables given here.

## References

1. B. Mohar and C. Thomassen, [*Graphs on Surfaces*](https://www.press.jhu.edu/books/title/1675/graphs-surfaces), Johns Hopkins University Press, 2001, §4.4, p. 121. The authors’ [Chapter 4 problem list](https://users.fmf.uni-lj.si/mohar/Book/BookProblems.html) states the requested self-contained-proof problem.
2. M. Jungerman, [*The genus of the symmetric quadripartite graph*](https://doi.org/10.1016/0095-8956(75)90083-0), J. Combin. Theory Ser. B 19 (1975), pp. 181–187.
3. A. T. White, [*Graphs, Groups and Surfaces*](https://shop.elsevier.com/books/graphs-groups-and-surfaces/white/978-0-444-87643-0), 2nd ed., North-Holland, 1984, Example 3, p. 169.
