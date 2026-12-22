# The conjecture

Castronuovo, Cori and Labbé (Castronuovo, Cori, and Labbé 2017, Definition 19 and conjecture, pp. 250–251) extend their word permutation $\Gamma$ beyond the previously proved case in which the letter counts differ by one. Their conjecture says that the cycles on odd-length words have odd length; cycles on even-length words with an odd number of $a$’s have even length; and both parities can occur on even-length words with an even number of $a$’s. We prove all three claims about words with their positions labelled, not taken modulo rotation.

# Pivots are the unmatched cyclic sites

On the line, repeatedly delete adjacent $ab$ (recording the pair of positions). The residual word consists of $p$ letters $b$ followed by $q$ letters $a$. They are the letters separating the Dyck pieces in Definition 19. If $p>q$, the pivots are the last $p-q$ residual $b$’s; if $q>p$, they are the first $q-p$ residual $a$’s. There are no pivots when $p=q$. The map complements each nonpivot letter.

On the circle, apply the same deletion rule. One legal order is to do the linear deletions first and then remove the pairs crossing the cut, starting with the last residual $a$ and the first residual $b$. Exactly the listed pivots remain. Pair deletion is independent of order: two available $ab$ pairs cannot overlap, and deletion of disjoint available pairs commutes; induction on the number of sites proves the assertion. Thus $\Gamma$ swaps the letters of every matched pair simultaneously, leaving every original site labelled.

For fewer $a$’s than $b$’s, put a ball at each $a$ and leave each $b$-box empty. This is the periodic box–ball update described by Yoshihara, Yura and Tokihiro (Yoshihara, Yura, and Tokihiro 2002, 3). It also agrees with the carrier update $T_\ell$ of Kuniba, Takagi and Takenouchi (Kuniba, Takagi, and Takenouchi 2006, (2.10), (2.13)) for capacity $\ell\ge L$, where $L$ is the number of sites. Indeed, cut immediately after an unmatched empty box. No matched pair can cross that cut: otherwise the unmatched site would have prevented the pair from ever becoming adjacent. Starting with an empty carrier, pick up a ball at an occupied site and put one down at an empty site if there is one to put down. The subsets of drop sites and pickup sites are those of the matched pairs by the usual stack implementation of adjacent-pair deletion. The carrier never holds more than the number of balls, and returns empty. This is a periodic carrier state in the convention of (Kuniba, Takagi, and Takenouchi 2006); their Proposition 2.1 ensures the output is unambiguous. Starting at the chosen cut only specifies the initial site of the carrier scan; it does not identify any rotations of the returned word. Equivalently, $T_\ell$ commutes with cyclic site rotation as stated after their (2.13).

If $b$ is the minority, reverse the circle and exchange $a,b$. This transformation sends oriented $ab$ pairs to oriented $ab$ pairs and conjugates the update to the preceding case. Equal counts and positive length give complete matching and hence complementation of the word, with period two. Constant words, including the empty word, are fixed.

# Odd lengths

Let $L$ be odd and $M$ the strictly smaller letter count, with $M>0$. Use the conserved soliton multiplicities $m_j$ of (Kuniba, Takagi, and Takenouchi 2006), so $\sum_j j m_j=M$, and put $H=\{j:m_j>0\}$. In their notation the vacancy numbers and period matrix are $$p_j=L-2\sum_k\min(j,k)m_k,\qquad
 F_{jk}=\delta_{jk}p_j+2\min(j,k)m_k,\quad j,k\in H .$$ Each $p_j$ is odd and positive, since $p_j\ge L-2M$. In particular $F\equiv I\pmod2$ and $\det F$ is odd.

By Theorem 4.6 and formula (4.22) of (Kuniba, Takagi, and Takenouchi 2006), a common period on this level set is the least positive integer in the intersection of $\mathbb Z$ and the groups $$\left(\frac{\det F}{\det F[j]}\right)\mathbb Z
 \quad(\det F[j]\ne0),$$ where $F[j]$ replaces column $j$ by the integer velocity vector $(\min(k,\ell))_{k\in H}$. The positive integer $|\det F|$ belongs to this intersection, so the common period divides it and is odd. The fundamental period of each labelled word divides that common period; extra internal symmetries can only shorten it by an integer factor.

# Even lengths

If $L$ is even and the number of $a$’s is odd, both letter counts are odd. The equal-count case is complementation. In the unequal-count case, consider the sum modulo two of the positions of the minority letters. Each matched pair has odd cyclic displacement: all positions strictly between the two partners along the oriented matching arc were removed in earlier pairs, so their number is even. This argument is unchanged under reversing the circle, and a wrap subtracts the even integer $L$. Therefore all $M$ minority letters switch to a site of the other parity, and their position sum toggles because $M$ is odd. The sum can return to its original value only after an even number of steps. For even length and an even number of $a$’s, the word $bbbb$ is fixed, whereas $aabb$ is in the two-cycle with $bbaa$.

# Related Work

The periodic box–ball update and the period formula are due to (Yoshihara, Yura, and Tokihiro 2002; Kuniba, Takagi, and Takenouchi 2006). The new connection here is the identification of the pivots in Definition 19 with its unmatched cyclic sites, which permits the parity deduction. No new period formula is claimed.

# AI Usage

An OpenAI research agent found the matching-map identification and the reduction to the odd determinant of the known period matrix.

# AI Reviewers

A separate OpenAI research agent checked the original conjecture and pivot indexing, the literal labelled carrier correspondence, the generic-period arithmetic and the even-length position-sum argument.





Castronuovo, Niccolò, Robert Cori, and Sébastien Labbé. 2017. “A Permutation on Words in a Two Letter Alphabet.” In *Combinatorics on Words*, 10432:240–51. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-319-66396-8_22>.





Kuniba, Atsuo, Taichiro Takagi, and Akira Takenouchi. 2006. “Bethe Ansatz and Inverse Scattering Transform in a Periodic Box–Ball System.” *Nuclear Physics B* 747: 354–97. <https://arxiv.org/abs/math/0602481>.





Yoshihara, Daisuke, Fumitaka Yura, and Tetsuji Tokihiro. 2002. “Fundamental Cycle of a Periodic Box-Ball System.” <https://arxiv.org/abs/nlin/0208042>.




