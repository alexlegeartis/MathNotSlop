# Statement and antecedents

The Tribonacci word $t$ is the fixed point starting in 0 of $0\mapsto01$, $1\mapsto02$, $2\mapsto0$. A palindrome pair is a product of two possibly empty palindromes. Borchert and Rampersad call it property **PP** if every factor of length $n$ is a palindrome pair for infinitely many $n$. They ask in (Borchert and Rampersad 2015, Conjecture 20, p. 15):

> The Tribonacci word does not have property PP.

They suggest Walnut and note that their computation ran out of memory. The automatic framework for the Tribonacci word is due to Mousavi and Shallit (Mousavi and Shallit 2015). Fici, Shallit and Simpson (Fici, Shallit, and Simpson 2025, sec. 5.5 of the extended version) already calculate a Walnut automaton for the pair predicate on individual factors, used to study the broader notion of palindromic periodicity. They do not calculate the set of lengths for which all factors are pairs. We calculate that set with a standalone endpoint/sum construction; neither the individual recognizer nor the general methodology is claimed as new.

# Numeration and addition

The weights $T_0,T_1,T_2$ are $1,2,4$, and $T_{j+3}=T_{j+2}+T_{j+1}+T_j$. Valid representations are most-significant-digit first, exclude $111$, and allow leading zeros. The valid strings of length $\ell$ are in lexicographic bijection with $0,\dots,T_\ell-1$: the initial blocks $0,10,110$ give the induction, with $\ell\le2$ direct. Comparisons on aligned tapes therefore use lexicographic order. The count of final consecutive ones is the letter of $t$ at the represented index. Indeed, append all valid final digits to the lexicographic list of valid strings, grouped by their parent strings: the final-run states $0,1,2$ then generate $01,02,0$, respectively. Starting at the empty string proves the claim.

For addition $x+y=z$, process the digit-difference polynomial $P$ with coefficients $d\in\{-1,0,1,2\}$ modulo $X^3-X^2-X-1$. Update its remainder by $(a,b,c)\mapsto(d+c,a+c,b+c)$ and test $L(a,b,c)=a+2b+4c=0$ at the end. This is the weighted digit sum by the recurrence. Send any coefficient of magnitude over 30 to a rejecting state, and intersect with valid numerals on each tape.

Here is a bound that makes this cutoff exact. The roots of the cubic are the real $\beta\in(1.8,1.9)$ and complex $\zeta,\bar\zeta$, with $\Re\zeta=(1-\beta)/2$, $|\zeta|^2=1/\beta$. In particular $|\zeta|<.75$, $|\Im\zeta|>.56$ and $|\beta-\zeta|>2.2$. For a root $r$ define $e_r(X)=\prod_{u\ne r}(X-u)/D_r$, where $D_r=\prod_{u\ne r}(r-u)$. Then $L(e_r)=(2+2r+1/r)/D_r$. We have $L(e_\beta)>.95$ because its numerator is greater than $5.6$ and its denominator less than $5.88$. Also $|L(e_\zeta)|<2.1$ because its numerator is less than $5$ in magnitude and $|D_\zeta|>2.2\cdot1.12$. The digit bound gives $|P(\zeta)|<8$. On an accepted input, interpolation of the remainder and $L=0$ give $|P(\beta)|<36$. Any prefix polynomial $Q$ therefore satisfies $|Q(\beta)|<36+2/(\beta-1)<38.5$ and $|Q(\zeta)|<8$. Each coefficient of $e_\beta$ is less than $.25$ in magnitude (the numerator coefficients are at most 1 and $D_\beta>2.2^2$), and each coefficient of $e_\zeta$ is less than $1.1$ (numerator coefficients less than $2.65$, denominator greater than $2.2\cdot1.12$). Interpolating the prefix remainder bounds its coefficients by $38.5\cdot.25+2\cdot8\cdot1.1<28$. The cap 30 is thus safe for all accepted words.

# Finite-state verification

Products combine synchronous predicates. In a projection, use the subset construction over all hidden digits, starting with the states reachable by any number of columns in which all visible digits are zero. This allows hidden numbers longer than the visible representations and is exact by leading-zero padding. Arithmetic and stated validity guards keep complements on the valid-numeral domain. Ordinary finite partition refinement preserves the accepted language.

Write $B(l,s)$ for the predicate that there are $l\le x\le y$ with $x+y=s$ and $t[x]\ne t[y]$. This is a product of comparisons, addition and letter automata, projected in $x,y$. The half-open factor $[l,r)$ is a palindrome precisely when $l\le r$ and there is no $s$ with $s+1=l+r$ and $B(l,s)$. Indeed the equation and $x\ge l$ imply $y\le r-1$, and every unequal mirror pair can be written in order. This includes the empty factor. Denote the resulting predicate by $P(l,r)$.

The pair predicate on $[i,j)$ is $\exists k\ (P(i,k)\wedge P(k,j))$. Intersect its complement with $i+n=j$ and project $i,j$ to obtain the lengths of factors that have a counterexample. Complement on valid numerals to obtain the desired language. The resulting automaton, with initial state 0, is $$\begin{array}{c|cc|c}
\text{state}&0&1&\text{accepts}\\\hline
0&0&1&\text{yes}\\
1&2&3&\text{yes}\\
2&4&3&\text{yes}\\
3&3&3&\text{no}\\
4&3&3&\text{yes}
\end{array}$$ Its language is $0^*\cup0^*1\cup0^*10\cup0^*100$, representing $0,1,2,4$. Construct the addition and word automata and apply the finite-state operations to the quantified predicates as described above. The symmetric difference of the resulting automaton with the displayed language has no reachable accepting state. This is a finite-state verification for every integer input, not a bounded range of lengths.

# AI Usage

OpenAI Dot located the historical question and antecedents, devised the endpoint/sum verification and integer adder, produced the exact length classification, and checked the finite-state calculation exactly.

# AI Reviewers

A separate OpenAI review independently checked the bounded-remainder addition proof, the variable padding and projection, the palindrome and pair predicates, and replayed the exact Node verifier.





Borchert, Adam, and Narad Rampersad. 2015. “Words with Many Palindrome Pair Factors.” *Electronic Journal of Combinatorics* 22 (4): P4.23. <https://doi.org/10.37236/5583>.





Fici, Gabriele, Jeffrey Shallit, and Jamie Simpson. 2025. “On Palindromic Periodicities.” In *36th Annual Symposium on Combinatorial Pattern Matching*, 331:11:1–14. Leibniz International Proceedings in Informatics. <https://doi.org/10.4230/LIPIcs.CPM.2025.11>.





Mousavi, Hamoon, and Jeffrey Shallit. 2015. “Mechanical Proofs of Properties of the Tribonacci Word.” In *Combinatorics on Words*. Vol. 9304. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-319-23660-5_15>.




