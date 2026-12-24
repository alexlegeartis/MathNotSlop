# Proof

# The conjecture

In the final section of their paper on the $r$-cubical lattice,
Ehrenborg and Readdy [@er p. 724] suggest that the maximal coefficient
of $\Psi(\Pi_n)$ is attained by the word formed by $n-3$ alternating
letters starting with $b$, followed by $b$. The question also appeared
in their 1995 conference paper [@fpsac]. In particular, at $n=14$ the
predicted word is $babababababb$.

::: theorem
For $n=14$ the coefficient of $abababababab$ is strictly greater than
that of $babababababb$. Their respective values are
$$238040324121600\quad\text{and}\quad236953449224310.$$ Thus the
maximal-coefficient conjecture is false.
:::

# Proof

Rank a partition by $n$ minus its number of blocks. Let
$S\subseteq\{1,\ldots,n-2\}$ and let $\alpha(S)$ count chains of the
prescribed ranks, with the bottom and top included. The flag
$h$-coefficient is
$$\beta(S)=\sum_{T\subseteq S}(-1)^{|S|-|T|}\alpha(T).$$ The
corresponding ab-word has $b$ at the ranks in $S$ and $a$ elsewhere. If
$T=\{t_1<\cdots<t_l\}$, with $t_0=0$ and $t_{l+1}=n-1$, then
$$\alpha(T)=\prod_{i=0}^l
\left\{\begin{matrix}n-t_i\\ n-t_{i+1}\end{matrix}\right\},$$ where the
braces denote Stirling numbers of the second kind. Indeed, the
coarsenings of a partition with $u$ blocks into $v$ blocks are in
bijection with partitions of its $u$ distinguishable blocks into $v$
nonempty groups. Multiplying at each successive rank proves the
identity, regardless of the sizes of the blocks. The Stirling recurrence
$$\left\{\begin{matrix}u\\v\end{matrix}\right\}=
\left\{\begin{matrix}u-1\\v-1\end{matrix}\right\}
+v\left\{\begin{matrix}u-1\\v\end{matrix}\right\}$$ with initial entry
$\left\{\begin{smallmatrix}0\\0\end{smallmatrix}\right\}=1$ computes all
entries using integer arithmetic. Substitution at $n=14$ yields
$$\begin{array}{c|r}
S & \beta(S)\\ \hline
\{1,3,5,7,9,11,12\} &236953449224310\\
\{2,4,6,8,10,12\} &238040324121600
\end{array}$$ and the difference is $1086874897290>0$. This proves the
theorem. The companion `check.py` evaluates exactly these two finite
sums with the given recurrence.

#### Scope.

We refute the stated prediction, without claiming a classification of
the maximizing word for general $n$. The flag definitions and Stirling
recurrence are classical.

#### AI Usage.

OpenAI Dot derived and evaluated the integer formula.

#### AI Reviewers.

Independent mathematical review checked the original prediction and the
exact coefficient calculation.
