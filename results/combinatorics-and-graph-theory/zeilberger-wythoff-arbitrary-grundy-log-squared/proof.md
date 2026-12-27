> The fourth optional challenge of April 30, 2012 asks: *find a fast way (much faster than our program GW(a,b)) to compute the value of the Grundy function for position \[a,b\]*. See [the challenge page](https://sites.math.rutgers.edu/~zeilberg/math640_12.html) and [the specified program](https://sites.math.rutgers.edu/~zeilberg/EM12/C28.txt). The page records a historical \$100 offer. We interpret the requested speedup in the precise asymptotic word-RAM sense and make no claim of current award eligibility.
>
> [Original question](https://sites.math.rutgers.edu/~zeilberg/math640_12.html)

# Statement and known narrow-band method

Write $G(i,j)$ for the Wythoff Grundy value. A legal move decreases one coordinate or decreases both by an equal positive amount. The value is the mex of the values at these positions. We work on a word-RAM with $O(\log(2+N))$-bit words, polynomially many addressable words, constant-time word Boolean operations and shifts, and ordinary word-sized integer arithmetic. The word length is sufficient to address all arrays below.

Zeilberger's program (Zeilberger 2012a) uses a remembered recursive procedure and lists all $i+j+\min(i,j)$ options at $(i,j)$. Every cell of the rectangle $[0,a]\times[0,b]$ is reached by row and column decrements. Thus its predecessor visits alone number $\Theta(MN^2)$, where $M=\min(a,b)+1$ and $N=\max(a,b)+1$. We count these visits rather than making assumptions about Maple's exact set-operation overhead.

We will construct a total algorithm taking $$O\left(\min\left\{M^2N,\frac{MN^2}{\log^2(2+N)}\right\}\right)$$ word operations. For thin rectangles, use the known Landman bounds (Landman 2002), $$\max(0,j-2i)\le G(i,j)\le i+j.$$ For completeness, the upper bound follows by induction on the sum of the coordinates. For the lower bound write $g=G(i,j)$; no earlier entry in row $i$ has value $g$. Among its $j$ earlier entries, at most $g$ are smaller. Every entry larger than $g$ has an option of value $g$ in an earlier row $r<i$. Each such row contains at most one $g$-entry, at some column $v_r$, which is a possible column or diagonal option for at most two of the entries in question, at columns $v_r$ and $v_r+i-r$. Therefore $j\le g+2i$. By symmetry assume $a\le b$. Insert the at most $2i$ vertical and diagonal predecessor values into a timestamped mark array, maintain a separate membership array of values used in the current row, and scan only the displayed interval. This takes $O(M^2N)$ time and $O(MN)$ words using the stored rectangle.

# Packed line groups and square tiles

Consider large $N$ and put $B=\max(1,\lfloor(\log_2N)/8\rfloor)$. For the tiled alternative suppose $M\ge B$. Pad the side lengths $a+1,b+1$ to multiples $H,J$ of $B$ and partition the padded rectangle into $B\times B$ tiles. Process the tiles row-major and process the cells within each tile row-major. This is a topological ordering of the moves: every predecessor lies in an earlier tile or is an earlier cell of the current tile. On a row, column or difference diagonal through a current cell, all previously processed cells are predecessors. Padding does not alter any original value. Let $U=H+J+1$, so $\{0,\dots,U-1\}$ includes every value in the padded board.

Separately group the horizontal rows, vertical columns and diagonals (indexed by $d=j-i$) into groups of $B$ consecutive lines. For each such group and each $h\in\{0,\dots,U-1\}$ store one $B$-bit mask indicating on which lines the color $h$ has already occurred. The diagonal indices are offset by $H$ to make them nonnegative. Arrays are initialized to zero. Assigning a color to a cell sets just three bits.

Take a tile with initial coordinates $(i_0,j_0)$, both multiples of $B$. In its local coordinates $(i,j)\in\{0,\dots,B-1\}^2$, the diagonal index is $j_0-i_0+j-i$. Its range lies in two consecutive groups beginning at $j_0-i_0-B$ and $j_0-i_0$ before the offset. Thus for each fixed color the entire tile uses four packed masks: one row group, one column group and those two diagonal groups. Concatenate them into a $4B$-bit key $\kappa$. For local cell $(i,j)$, the relevant bit indices in the key are $i$, $B+j$ and $3B+j-i$, counting from zero. Call a cell *externally open* for color $h$ if these three bits are zero when the key is read *before any cell in this tile is processed*. The external predecessor sets are then fixed for all cells on the corresponding lines of the tile. The number of possible keys is $$K=2^{4B}=O(\sqrt N).$$ Fetching and concatenating four stored words takes constant time.

# Dynamic lists of open cells

For every possible key $\kappa$ precompute a doubly linked list of the externally open cells. The list records for every local cell are addressed by $(\kappa,iB+j)$; the head is indexed by $\kappa$. Membership in the initial list is testable in constant time by the three bits above. The universal table takes $O(KB^2)$ time and words to construct.

For each tile reset a working copy of these lists, declare all its cells active, and make an empty candidate list for each cell. With $Q=3B+1$, scan colors $h=0,\dots,U-1$ in increasing order *before* assigning any cells in the tile:

1.  Fetch the external key of $h$. Traverse its working list of active open cells. Append $h$ to the candidate list of each visited cell.

2.  When a cell has acquired $Q$ candidates, deactivate it and delete it from all universal working lists containing it. This costs $O(K)$: for each possible key test initial membership, then update the doubly linked list if the cell belongs to it. Save the next pointer in the list currently being traversed before this deletion.

The working list for each key always consists of precisely its open cells which have not yet acquired $Q$ candidates. Therefore the list of each cell contains its first $Q$ externally open colors, or all if there are fewer. Resetting costs $O(KB^2)$; each scanned color entails a constant-time lookup and each list iteration appends one candidate. There are at most $B^2Q$ appends and at most $B^2$ deactivations, each costing $O(K)$. The complete preparation of one tile takes $$O(U+B^2Q+B^2K)=O(N+B^3+B^2\sqrt N)=O(N).$$

Now process the tile's cells row-major. At each cell inspect its candidate colors in increasing order, checking the *current* row, column and diagonal masks at each candidate. Choose the first candidate for which all three bits are zero, then set the three bits of that color. This is exactly the required mex. Indeed, any externally blocked color remains blocked. Only $3(B-1)$ preceding cells at most lie on its three predecessor lines inside the tile. Consequently at most $3(B-1)$ distinct externally open colors can have become blocked by local assignments. If the candidate list was truncated, its first $Q$ colors cannot all be blocked now; if it was not truncated, it contains all externally open colors and at least one must remain open by the upper bound on the true Grundy value (using induction over the computation). The first still-open candidate is therefore the smallest absent color. This proves correctness for every cell by induction. There are at most $B^2Q=O(B^3)$ additional candidate tests and $B^2$ bit-setting updates per tile.

# Complexity and scope

There are $O(MN/B^2)$ tiles since $M\ge B$ and padding increases each side by at most a factor two. Each costs $O(N)$ work, giving $O(MN^2/\log^2N)$. The packed global arrays require $O(N^2/B)$ words and initialization time, which is within the time bound since $M\ge B$. Other working memory is $O(KB^2+B^3)$ words; total space is $O(N^2/\log N)$ words. Values need not be separately stored if only the requested value is output. The universal table is constructed within the same bound, not assumed given for free. When $M<B$, the $O(M^2N)$ method is already smaller asymptotically than $MN^2/\log^2N$. Otherwise select the better of the two bounds. Bounded small $N$ is handled directly.

# Related Work

For balanced rectangles our bound saves a logarithmic factor over ordinary packed line-bitsets (Landman 2002; Duchêne et al. 2019; Dress, Flammenkamp, and Pink 1999), and two over the predecessor visits of Zeilberger's memoized program (Zeilberger 2012b, 2012a). The new device is the logarithmic square tile with active lists, using classical Four Russians tabulation (Arlazarov et al. 1970). Sparse fixed-value methods (Blass and Fraenkel 1990; Nivasch 2009) are different; Nivasch's recursive logarithmic algorithm is conditional. We prove a total arbitrary-value algorithm, not a practical speedup, a polynomial-in-input-bit-length bound, or prize acceptance.

The accompanying `check.py` compares the active-list implementation with direct mex: 9,016 cells in 15 rectangles agree. This checks implementation, not runtime.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the packed tile, active-list amortization, proof and replay, and checked the primary sources.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked all invariants, the quota bound, padding, preprocessing, memory, the thin-rectangle fallback and the specified Maple program. No human peer review or Lean formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-arlazarov1970 .csl-entry}
Arlazarov, V. L., E. A. Dinitz, M. A. Kronrod, and I. A. Faradzhev. 1970. "On Economical Construction of the Transitive Closure of an Oriented Graph." *Doklady Akademii Nauk SSSR* 194 (3): 487--88.
:::

::: {#ref-blass1990 .csl-entry}
Blass, Uri, and Aviezri S. Fraenkel. 1990. "The Sprague--Grundy Function for Wythoff's Game." *Theoretical Computer Science* 75: 311--33. <https://doi.org/10.1016/0304-3975(90)90098-3>.
:::

::: {#ref-dress1999 .csl-entry}
Dress, Andreas, Achim Flammenkamp, and Norbert Pink. 1999. "Additive Periodicity of the Sprague--Grundy Function of Certain Nim Games." *Advances in Applied Mathematics* 22 (2): 249--70. <https://doi.org/10.1006/aama.1998.0632>.
:::

::: {#ref-visions2019 .csl-entry}
Duchêne, Eric, Aviezri S. Fraenkel, Vladimir Gurvich, Nhan Bao Ho, Clark Kimberling, and Urban Larsson. 2019. "Wythoff Visions." In *Games of No Chance 5*, 70:35--87. MSRI Publications. Cambridge University Press. <https://doi.org/10.1017/9781108641999.003>.
:::

::: {#ref-landman2002 .csl-entry}
Landman, Howard A. 2002. "A Simple FSM-Based Proof of the Additive Periodicity of the Sprague--Grundy Function of Wythoff's Game." In *More Games of No Chance*, 42:383--86. MSRI Publications. Cambridge University Press. <https://library.slmath.org/books/Book42/files/landman.pdf>.
:::

::: {#ref-nivasch2009 .csl-entry}
Nivasch, Gabriel. 2009. "More on the Sprague--Grundy Function for Wythoff's Game." In *Games of No Chance 3*, 56:377--410. MSRI Publications. Cambridge University Press. <https://library.slmath.org/books/Book56/files/43nivasch.pdf>.
:::

::: {#ref-zeilberger2012code .csl-entry}
Zeilberger, Doron. 2012a. "C28.txt." <https://sites.math.rutgers.edu/~zeilberg/EM12/C28.txt>.
:::

::: {#ref-zeilberger2012 .csl-entry}
---------. 2012b. "Math 640: Experimental Mathematics, Spring 2012." <https://sites.math.rutgers.edu/~zeilberg/math640_12.html>.
:::
:::
