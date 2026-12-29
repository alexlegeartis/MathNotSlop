# Exact starting columns of Lucas–Wythoff tails (2020)

Alexey Kravatskiy

## Abstract

We answer Kimberling's 2020 question about the first occurrence of a Wythoff pair in each row of the two Lucas–Wythoff arrays. The starting column of the persistent Wythoff tail and the index of its Wythoff row are given explicitly in terms of the fractional part of $n\varphi$. Because the first array contains an inserted column, its earliest winning pair can precede its persistent tail. We determine that first pair as well as the earliest pair of adjacent entries in a Wythoff row.

## The question and exact formulas

In [Section 2, p. 6 of Kimberling (2020)](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.pdf#page=6), the author asks where the first Wythoff pair occurs in each row of either Lucas–Wythoff array. The inserted second column of the first array makes it necessary to distinguish a literal first occurrence from the beginning of a persistent tail.

Let $\varphi=(1+\sqrt5)/2$, and for each positive integer $n$ write

$$
A=\lfloor n\varphi\rfloor,\quad t=\{n\varphi\},\quad
T=1/\sqrt5,\quad H=1/(3-\varphi).
$$

Neither $t=T=(2\varphi-1)/5$ nor $t=H=(\varphi+2)/5$ is possible for integer $n$, by irrationality. Use the array definitions of [Kimberling (2020), Theorems 4–5](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.pdf#page=3):

- Row $m$ of the Wythoff array $W$ begins with $(B+m-1,2B+m-1)$, where $B=\lfloor m\varphi\rfloor$, and follows the Fibonacci recurrence.
- Row $n$ of the second Lucas–Wythoff array $r^*$ has entries $r^*_{n,k}=A L_k+(n-1)L_{k-1}$, $k\ge1$, where $L_0=2$, $L_1=1$ are the initial Lucas numbers.
- The first array $r$ is obtained by inserting the entry $r^*_{n,1}+1$ between the first and second entries of $r^*$.

A winning Wythoff pair is $(\lfloor d\varphi\rfloor,\lfloor d\varphi\rfloor+d)$ for a positive integer $d$. An adjacent pair of $W$ is any two consecutive entries in a row of $W$. Every winning pair occurs in $W$, but not every adjacent pair is winning. A persistent Wythoff tail is the remaining part of a row that agrees term by term with a tail of a single row of $W$.

**Theorem.** For the second Lucas–Wythoff array, the earliest winning Wythoff pair, the earliest adjacent pair of $W$, and the earliest persistent Wythoff tail all begin at column

$$
j(n)=\begin{cases}3,&t>T,\\5,&t<T.\end{cases}
$$

The persistent tail begins at column 1 of row

$$
m(n)=\begin{cases} A+2n-1,&t>T,\\4A+3n-2,&t<T.\end{cases}
$$

For the first Lucas–Wythoff array the persistent tail starts at column $j(n)+1$, with the same $m(n)$. The earliest winning pair in this array starts at

$$
\begin{cases}
1,&n=1,\\
2,&n>1,\ t<T,\\
4,&n>1,\ t>T.
\end{cases}
$$

Its earliest adjacent pair of $W$ starts at

$$
\begin{cases}
1,&n=1,\\
2,&n>1,\ t<H,\\
4,&n>1,\ t>H.
\end{cases}
$$

The first four values of $m(n)$ are $2,16,9,13$, as in Kimberling's examples.

## Proof

### Recognizing a pair of entries in $W$

For positive integers $a<b$, set $e=b-\varphi a$. Since $\varphi(b-a)-a=\varphi e$, the pair $(a,b)$ is winning exactly when $0<e<\varphi^{-1}$. Under the Fibonacci transition $(a,b)\mapsto(b,a+b)$, the deviation changes to $-e/\varphi$.

For the first two entries of row $m$, put $B=\lfloor m\varphi\rfloor$ and $u=\{m\varphi\}$. Then

$$
e=(2-\varphi)B+(1-\varphi)(m-1)=\varphi^{-1}-\varphi^{-2}u.
$$

Thus $\varphi^{-3}<e<\varphi^{-1}$. Conversely, if $e$ lies in this interval, set $m=2a-b+1$ and $B=b-a>0$. We have

$$
\varphi m-B=\varphi-\varphi^2e\in(0,1).
$$

Thus $m\ge1$ and $B=\lfloor m\varphi\rfloor$. Substitution gives $a=B+m-1$, $b=2B+m-1$. This characterizes the first pair of every row of $W$.

We also have

$$
(a,b)\text{ is adjacent in }W\quad\Longleftrightarrow\quad
-\varphi^{-2}<e<\varphi^{-1}. \tag{1}
$$

Necessity follows by repeatedly applying the Fibonacci transition to the first pair of a row. Conversely, if $e<0$, apply the inverse transition $(a,b)\mapsto(b-a,a)$ to obtain a positive deviation $-\varphi e\in(0,\varphi^{-1})$. When the positive deviation is below $\varphi^{-3}$, repeat two inverse transitions, multiplying the deviation by $\varphi^2$ each time, until it is in $(\varphi^{-3},\varphi^{-1})$. The inverse transitions are legitimate: if $a\ge2$ and $e$ satisfies (1), then $a<b<2a$, so $(b-a,a)$ is positive and increasing. If $a=1$, the only possible $b$ satisfying (1) is 2, and the first-column condition already holds. Equalities at the boundary, and $e=0$, are excluded by irrationality; for instance $e=\varphi^{-3}=2\varphi-3$ would imply $b+3=\varphi(a+2)$. The reverse process therefore reaches the first pair of a row of $W$, establishing (1).

The general Wythoff array formula and predecessor relations are classical; see [Kimberling (1994), p. 314](https://www.fq.math.ca/Scanned/32-4/kimberling.pdf#page=14), [Kimberling (1995)](https://www.fq.math.ca/Scanned/33-1/kimberling.pdf), and the [OEIS A035513 comment of March 5, 2020](https://oeis.org/A035513). The deviation test above is convenient for both specified Lucas–Wythoff arrays.

### The second Lucas–Wythoff array

Let $a_k=r^*_{n,k}$. Then

$$
a_1=A+2(n-1),\qquad a_2=3A+(n-1).
$$

The deviation of the first pair is

$$
E=(3-\varphi)A+(1-2\varphi)(n-1)=\sqrt5-(3-\varphi)t.
$$

In particular $\varphi^{-1}<E<\sqrt5$. For a pair starting at column $k$ the deviation equals $e_k=(-1/\varphi)^{k-1}E$. Columns 1 and 2 fail (1). At column 3 the condition is $E/\varphi^2<\varphi^{-1}$, or $E<\varphi$, which is equivalent to $t>T$. If this holds, then $E/\varphi^2>\varphi^{-3}$, so the pair is a first-column pair in $W$. By the recurrence, the whole remaining row agrees with the corresponding row of $W$.

If $E>\varphi$, columns 3 and 4 also fail (1). But $E/\varphi^4$ lies in $(\varphi^{-3},\varphi^{-1})$, using $E>\varphi$ and $E<\sqrt5<\varphi^3$. Hence column 5 is a first-column pair of $W$. This proves all three assertions about the first occurrence. Positive deviations correspond to winning pairs, so every second pair in the persistent tail is winning.

In either case its row number is $m=2a_j-a_{j+1}+1$. Substituting

$$
\begin{aligned}
a_3&=4A+3(n-1), &a_4&=7A+4(n-1),\\
a_5&=11A+7(n-1),&a_6&=18A+11(n-1)
\end{aligned}
$$

gives the claimed two values.

### The first Lucas–Wythoff array

The first array's row is $(a_1,a_1+1,a_2,a_3,a_4,\ldots)$. From column 3 onward the pairs coincide with the corresponding pairs of the second array, with column indices increased by one. The pair starting at column 3 coincides with the failed pair at column 2 of the second array. Thus no persistent tail can start at columns 1 or 2, and the first persistent tail starts at column $j+1$.

The deviations of the first and second pairs are respectively

$$
1-a_1/\varphi,\qquad E-\varphi.
$$

If $n=1$, the first pair is $(1,2)$, which is winning. If $n>1$, then $a_1\ge5$, so the first deviation is smaller than $-\varphi^{-2}$ and the pair is not even adjacent in $W$.

As $E<\sqrt5=\varphi+\varphi^{-1}$, the second deviation is always less than $\varphi^{-1}$. It is positive exactly when $E>\varphi$, that is, $t<T$. It exceeds $-\varphi^{-2}$ exactly when

$$
E>\varphi-\varphi^{-2}=\sqrt5-1,
$$

or $t<H$. Since $H>T$, failure of the relevant second-pair condition in either case implies $t>T$. Column 4 is then the first persistent pair and is winning. This proves both asserted literal first-pair formulas.

For example, row 2 of the first array begins

$$
5,\ 6,\ 10,\ 15,\ 25,\ 40,\ 65,\ldots.
$$

The pair $(6,10)$ is winning, but the next overlapping pair $(10,15)$ is not adjacent in $W$, and the next disjoint pair $(15,25)$ is not winning. The persistent tail actually starts at column 6, with $(40,65)$ in row 16 of $W$. This shows why the parenthetical observation in the 2020 question requires care for the first array.

## Related results

The array formulas are due to Kimberling ([2020](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.pdf), [OEIS A335499](https://oeis.org/A335499), [OEIS A335500](https://oeis.org/A335500)), building on the earlier Wythoff and Zeckendorf array theory. The existence of an eventual Wythoff tail for any positive Fibonacci recurrence sequence is known (and is already noted in the source question); see also [OEIS A349550](https://oeis.org/A349550). Stier's [OEIS A220249](https://oeis.org/A220249) concerns multiples of tails of the single Lucas sequence, and the backward recurrence construction in the Wythoff triangle is recorded in [OEIS A166310](https://oeis.org/A166310). The contribution here is the explicit first-pair and persistent-tail formulas for both specified Lucas–Wythoff arrays, including their corresponding row numbers, not these general array properties.

## AI Usage

Research led by OpenAI Dot, including the mathematical construction and proof.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, original question, and scoped literature search. No human or formal kernel verification is claimed.
