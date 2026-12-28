# Finite-Alphabet Wilf Equivalence in Generalized Factor Order (2008)

## Question and theorem

In generalized factor order, \(p\le w\) means a consecutive factor of \(w\) of length \(|p|\) dominates \(p\) componentwise. Give every word \(w=w_1\cdots w_n\) the weight \(t^n x^{\sum_iw_i}\). Two patterns are Wilf equivalent if the generating functions of words containing them agree, equivalently if their avoidance generating functions agree. Write \(\sim\) for the relation over the positive integers and \(\sim_m\) for that over \([m]=\{1,\ldots,m\}\).

Kitaev, Liese, Remmel and Sagan ask in [Section 8.4(2), p. 21 (2008)](https://arxiv.org/pdf/0806.3469v1#page=21), repeated in the [2009 published version, p. 22](https://emis.de/ft/6274#page=22), whether \(u\sim_m v\) if and only if \(u\sim v\) for words in \([m]^*\).

**Theorem.** \(u=223133\) and \(v=233213\) satisfy \(u\sim_3 v\) but \(u\not\sim v\). The unrestricted avoidance generating functions at length eight have difference \(-x^{22}/(1-x)^7\), in the order \(u\) minus \(v\).

## Exact finite-alphabet equality

Introduce independent letter weights \(A,B,C\) for the categories \(1,2,\ge3\), respectively. Both patterns have length six and maximum three. To construct the weighted suffix automaton, store the subset of \(k\in\{1,\ldots,5\}\) for which the current suffix of length \(k\) dominates the first \(k\) pattern letters. Label that subset by the mask \(\sum_k 2^{k-1}\). When appending a letter in category \(d\), the new state contains 1 exactly when \(d\ge p_1\), and contains \(k+1\) exactly when the previous state contains \(k\) and \(d\ge p_{k+1}\). Reject whenever a suffix of length six is completed. All other states are accepting, and the initial mask is zero. This recurrence is equivalent to the definition of generalized factor avoidance.

Here is the complete table after identifying masks having identical outgoing transitions. Each triple gives target indices \(0,\ldots,8\) for the respective categories \(1,2,3\); \(-1\) denotes rejection.

| Index | u masks | u triple | v masks | v triple |
|---:|:---|:---|:---|:---|
|0|0|(0,1,1)|0|(0,1,1)|
|1|1|(0,2,2)|1|(0,1,2)|
|2|3|(0,2,3)|3|(0,1,3)|
|3|7|(4,5,6)|7|(0,4,5)|
|4|8|(0,1,7)|9|(6,6,6)|
|5|11|(0,2,8)|15|(6,7,8)|
|6|15|(4,5,8)|16,17,19|(0,1,-1)|
|7|17|(0,2,-1)|25|(6,6,-1)|
|8|23,31|(4,5,-1)|31|(6,7,-1)|

The suffix recurrence directly verifies every mask and row. Every nonrejecting successor is in the list, and the mask identifications preserve the weighted avoiding language.

Define the nine-dimensional transition matrix \(M_p(i,j)\) as the sum of weights \(A,B,C\) having target \(j\) in row \(i\), with no contribution from rejection. Then
\[
G_p=e_0^\top(I-M_p)^{-1}{\bf1}=N_p/D_p,
\qquad D_p=\det(I-M_p),
\]
where \(N_p\) is the determinant obtained by replacing column 0 of \(I-M_p\) with the all-ones vector, by Cramer's rule. The inverse exists formally because \(M_p\) has zero constant part.

The polynomial differences are
\[
\begin{aligned}
N_u-N_v&=C^2(AC-B^2)(C+1)(C^2+1),\\
D_u-D_v&=-C^2(AC-B^2)(AC^3+AC^2+AC+A+BC^2+BC+B-1).
\end{aligned}
\]
For explicit verification from the table, given a determinant matrix \(H\), initialize \(f(\varnothing)=1\) and use
\[
f(S)=\sum_{j\in S}(-1)^{|S|+\operatorname{rk}_S(j)}
 H_{|S|-1,j}f(S\setminus\{j\})
\]
for each subset \(S\) of the column indices \(0,\ldots,8\), where the rank starts at one. This is last-row expansion of the submatrix of the first \(|S|\) rows and columns \(S\). Evaluating at the full set gives the determinant. The individual expressions for \(u\) are
\[
\begin{aligned}
N_u={}&AB(C^5+C^4+C^3)+A(C^6+2C^5+2C^4+C^3)\\
&+B^2(C^4+C^3)+B(C^5+3C^4+2C^3+C^2)\\
&+C^5+C^4+C^3+C^2+C+1,\\
D_u={}&-A^2B(C^5+C^4+C^3)-A^2(C^6+2C^5+2C^4+C^3)\\
&-AB^2(C^4+C^3)-AB(C^5+3C^4+2C^3+C^2)\\
&-A(C^2+C+1)-B^2(C^3+C^2)-B(C+1)+1.
\end{aligned}
\]
The two denominators have constant term 1.

For the literal alphabet \([3]\), \(A=tx,\ B=tx^2,\ C=tx^3\). Then \(AC=B^2\), so both determinant differences vanish. It follows that \(G_u=G_v\) exactly in the desired specialization, for all lengths and sums.

## Unrestricted inequality

Set \(a=x,b=x^2,c=x^3/(1-x)\). A coordinate with threshold 1, 2 or 3 imposes a factor \(a+b+c,b+c,c\), respectively. For words of length eight, occurrences of either length-six pattern can start at 1, 2 or 3. By inclusion-exclusion the single-occurrence terms agree (the two patterns have the same multiset). The intersections of two neighboring occurrence starts also agree: each imposes two thresholds 2 and five thresholds 3, with one free coordinate.

The maximum threshold vectors for occurrences at starts 1 and 3 are
\[
(2,2,3,2,3,3,3,3),\quad (2,3,3,3,3,3,1,3)
\]
for \(u,v\). The corresponding vectors for all three starts are
\[
(2,2,3,3,3,3,3,3),\quad (2,3,3,3,3,3,3,3).
\]
Thus the difference in avoidance functions at length eight is
\[
\begin{aligned}
 &(b+c)^3c^5-(a+b+c)(b+c)c^6-(b+c)^2c^6+(b+c)c^7\\
 &=c^5(b+c)(b^2-ac)=-\frac{x^{22}}{(1-x)^7}.
\end{aligned}
\]
Pair intersections have the positive sign, the triple intersection the negative sign. The coefficient of \(x^{22}\) differs by one, so unrestricted equivalence fails. This completes the refutation.

## Related Work

The original source provides the finite-state rationality method. [Langley–Liese–Remmel (2011), Theorem 11, p. 22](https://cs.uwaterloo.ca/journals/JIS/VOL14/Langley/langley2.pdf#page=22) (Theorem 7, p. 21 of their [2010 preprint](https://arxiv.org/pdf/1005.4372v1#page=21)) concerns finer separate variables for each alphabet letter, not merely length and sum; our independent-weight difference at length eight is \(C^5(B+C)(B^2-AC)\), which is not identically zero. [Pantone–Vatter (2014)](https://doi.org/10.46298/dmtcs.2394) establish a rearrangement theorem for strong equivalence and resolve the separate increment converse. [Fidler et al. (2018), Section 5](https://arxiv.org/pdf/1612.09003#page=7) give the distinct strongly equivalent but not shift-equivalent pair (223133, 233132). These results do not give the present finite-equivalence/unrestricted-nonequivalence pair.

Only the biconditional of Section 8.4(2) is refuted, not the other implication separately or minimality of the example. OpenAI Dot developed the counterexample and exact proof; a separate OpenAI researcher reconstructed the automata, verified the determinant identities and length-eight count, and checked the primary source and scoped priority. No claim of exhaustive firstness or kernel formalization.
