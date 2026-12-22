# Original Question

Bahls and Mahoney asked in 2014: *What is $U(M_n)$, for the Möbius ladder $M_n$?* (Bahls and Mahoney 2014, Question 2, p. 84) We write $M_n$ for the ordinary cubic Möbius ladder with $n$ rungs and $2n$ vertices (McSorley 1998). An $L(2,1)$-labeling assigns integers so that adjacent labels differ by at least two and labels at distance two are distinct. Its span is the largest label minus the smallest. For an optimal labeling, a vertex may be expanded if we can add a new vertex adjacent to it and all its neighbors, giving the new vertex a label in the existing range while keeping all original labels. The utility $U(G)$ is the largest number of vertices where such an individual expansion is possible, over minimum-span labelings. Expansions are counted individually, not performed together.

# Related Work

Bahls and Mahoney determined utility for several families, including prism graphs (Bahls and Mahoney 2014). Rojas and Diaz found the minimum span for the ordinary Möbius ladder, but did not determine utility (Rojas and Diaz 2013). We recover that span as part of the proof.



**Theorem 1**. *For $n=2,3,4$, $U(M_n)=0$. For all $n\ge5$, $$U(M_n)=\frac{2n-d_{n\bmod 3}}{3},\qquad (d_0,d_1,d_2)=(9,14,7).$$*



# Rung Words

A normalized labeling uses labels in $\{0,\ldots,L\}$. A vertex is expandable exactly when its label can be changed by at least two without invalidating the labeling (Bahls and Mahoney 2014, Lemma 4.1): the added vertex sees the original adjacent and distance-two exclusion conditions, and is adjacent to the vertex being expanded.

Write rung $i$ as $(x_i,y_i)$, with a within-rung edge and corresponding rails joined between consecutive rungs. Extend the sequence by $(x_{i+n},y_{i+n})=(y_i,x_i)$. The conditions are $$|x_i-y_i|\ge2,\quad |x_i-x_{i+1}|,|y_i-y_{i+1}|\ge2,\quad
x_i\ne y_{i+1},\ y_i\ne x_{i+1},\quad
x_i\ne x_{i+2},\ y_i\ne y_{i+2}.$$ These exhaust paths of length one and two, including across the twist.

Form a directed graph on legal words of four rungs. An arc appends one rung and shifts away the first, enforcing the above conditions on the five-rung window. Give it weight $w$ equal to the number of expandable vertices in the middle rung. For each of its two entries, forbid each label within one of the original label or of any of the three adjacent labels, and forbid the four distance-two labels. The vertex counts if any label survives. Let $J$ swap the rails at every rung; it preserves arc weights. A labeling of $M_n$ is exactly a length-$n$ walk $s\to Js$, of weight equal to its number of expandable vertices. To see the reverse implication, append the $J$-image of the walk and repeat; this gives exactly the twisted sequence of rungs. A positive-weight walk can rotate its start to a positive arc. Continuing across the former endpoint uses $J$-image arcs, so the new walk still has relative endpoint $J$ of its own start.

# Upper Bound for Every Order

At $L=5$, the state graph has 32 states and 36 arcs. The checker verifies that no state $s$ can reach $Js$. Hence for $n\ge3$ the minimum span is at least six. At $L=6$, there are 1248 states, 3320 arcs of weight zero and 64 arcs of weight one. Put cost $2-3w$ on each arc, so a walk of length $n$ and utility $W$ has cost $2n-3W$. Lift the state graph to three phases, advancing the phase by one modulo three along every arc.

The certificate computes an integer potential $\phi$ and checks that every reduced arc cost $c'(u,v)=2-3w+\phi(u)-\phi(v)$ is nonnegative. For each of the 40 tails $s$ of positive arcs, it checks a function $D$ on the lift with $D(s,0)=0$ and $D(v)\le D(u)+c'(u,v)$ on every lifted arc. These inequalities imply that any walk ending at $(Js,r)$ has original cost at least $D(Js,r)+\phi(Js)-\phi(s)$. The minima over the 40 starts for phases $0,1,2$ are $9,14,7$, respectively. This is a finite integer comparison, independent of $n$, bounding every positive-utility walk. For $n\ge5$ a zero-utility walk already satisfies the bound.

# Optimal Labelings

Here $xy$ denotes the rung $(x,y)$. The following witnesses, including distances across the twist, are checked by the certificate: $$\begin{array}{c|l|c}
n & \text{rung word} & W \\ \hline
5 & 04,52,30,14,62 & 1\\
6 & 14,36,52,14,60,25 & 1\\
7 & 14,36,52,14,30,62,05 & 0\\
8 & 03,25,41,03,25,40,62,14 & 3
\end{array}$$ The triples $14,36,52$ and $03,25,41$, when repeated, each give a length-three closed walk of weight two. The first is based at the initial four-rung state of the words for $n=6,7$ and the second at the initial state for $n=8$. Inserting any number of copies of the appropriate closed walk preserves the twisted endpoint. Thus the witnesses prove span six and attain the upper bound in all three residue classes.

For completeness, $M_2=K_4$, whose minimum-span labels $0,2,4,6$ are rigid. For $M_3=K_{3,3}$ every label is distinct because the diameter is two. The sorted label order must switch between the two parts at least once, requiring a gap. Span six is attained by $0,1,2$ and $4,5,6$ on the two parts, and every optimum has exactly one gap separating the two parts. No vertex can use this label, because one of the two gap endpoints is adjacent to it. The graph $M_4$ also has diameter two, so it needs eight distinct labels. The order $0,2,4,6,1,3,5,7$ of vertices along increasing label has consecutive vertices nonadjacent in $C_8$ with antipodal edges, and attains span seven. Since all labels are occupied, no expansion is possible.

# Reproduction

Run `node verify.js`. The verifier constructs the two finite rung graphs directly, checks the reachability obstruction for span five with the rail-reversed targets, validates all integer potential inequalities, and checks the four base words and the three insertion loops. The finite comparison certifies the formula for all orders through the argument above; no search over ladder size is used.

# AI Usage

An OpenAI research agent found the twisted rung model, the finite deficit certificate, and the repeating optimal labelings.

# AI Reviewers

A separate OpenAI researcher independently checked the original question, the local expansion conditions, the twisted-walk correspondence, the phase and potential inequalities, the repeatable witnesses and the small cases. The reviewer replayed the unchanged verifier and obtained the same exact minima.





Bahls, Patrick, and Thomas Mahoney. 2014. “Utility and Expandability of Channel Assignments.” *Ars Combinatoria* 114: 73–85. <https://combinatorialpress.com/article/ars/Volume%20114/volume-114-paper-7.pdf>.





McSorley, John P. 1998. “Counting Structures in the Möbius Ladder.” *Discrete Mathematics* 184: 137–64. <https://doi.org/10.1016/S0012-365X(97)00086-1>.





Rojas, Anthony, and Kyle Diaz. 2013. “Distance Labelings of Möbius Ladders.” Major Qualifying Project, Worcester Polytechnic Institute. <https://www.academia.edu/108172934/Distance_Labelings_of_M%C3%B6bius_Ladders_A_Major_Qualifying_Project_Report>.




