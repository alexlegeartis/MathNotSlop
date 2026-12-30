# The dimension-dependent failure of a Hadamard-product order inequality (2000)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Zhan's proposed Loewner-order inequality for the absolute value of a Hadamard product fails already for real $2\times2$ matrices. For rank-one pairs, the least multiplicative factor that restores the inequality is determined exactly, and its maximum over all pairs of size $n$ is $\sqrt n$. Invertible pairs constructed from Fourier matrices also require a factor asymptotic to $\sqrt n$. Thus no dimension-independent factor suffices, even if both input matrices are invertible.

## Original question
For complex square matrices write $A\circ B$ for the entrywise product, $|A|=(A^*A)^{1/2}$, and $\le$ for the Loewner order. In Question 1 of his 2000 paper ([Zhan 2000](https://doi.org/10.1080/03081080008818642)), reposed as Question 3.12 on p. 35 of ([Zhan 2002](https://doi.org/10.1007/978-3-540-45421-2_3)), Zhan asks whether for every $A,B\in M_n(\mathbb C)$ there are unitary $U,V$ with
$$
 |A\circ B|\le (U|A|U^*)\circ(V|B|V^*).
\tag{1}
$$
The wording of the 2000 question is reproduced in the zbMATH review; the later book states it explicitly and attributes it to the earlier paper. We have not consulted the full 2000 article. The neighboring Question 3.13 concerns singular values instead of Loewner order and is not addressed here.

We prove that (1) fails. More precisely, we determine the least nonnegative scalar $C$ for which
$$
 |A\circ B|\le C(U|A|U^*)\circ(V|B|V^*)
\tag{2}
$$
holds with suitable unitaries when both inputs have rank one, and give a quantitative obstruction for invertible inputs.

## Exact rank-one factor
**Theorem.**
Let $A=auv^*$ and $B=bxy^*$, where $a,b>0$ and $u,v,x,y$ are unit vectors in $\mathbb C^n$. Put $\ell=u\circ x$ and $r=v\circ y$. If $\ell=0$ or $r=0$, the least factor in (2) is zero. Otherwise it is
$$
 C_{\min}(A,B)=\frac{\|\ell\|_2\|r\|_1^2}{\|r\|_2}.
\tag{3}
$$
The largest such minimum among all rank-one pairs of dimension $n$ is $\sqrt n$.

**Proof.**
We have $A\circ B=ab\ell r^*$, so the zero cases are immediate. Otherwise, with $\widehat r=r/\|r\|_2$,
$$
 |A\circ B|=ab\|\ell\|_2\|r\|_2\,\widehat r\widehat r^*.
$$
Also $|A|=avv^*$ and $|B|=byy^*$. Their unitary orbits consist of all $app^*$ and $bqq^*$ respectively for unit vectors $p,q$. The corresponding Schur product is $abww^*$ where $w=p\circ q$.

If (2) holds, the nonzero left side forces $C>0$ and $w\ne0$. Taking quadratic forms on the kernel of $ww^*$ gives $\ker(ww^*)\subseteq\ker(\widehat r\widehat r^*)$. Thus $w=\gamma\widehat r$ for some nonzero scalar $\gamma$, and the required order is exactly
$$
 C|\gamma|^2\ge\|\ell\|_2\|r\|_2.
$$
The Cauchy–Schwarz inequality gives $\|w\|_1\le\|p\|_2\|q\|_2=1$, hence $|\gamma|\le1/\|\widehat r\|_1$. Therefore $C\ge\|\ell\|_2\|r\|_1^2/\|r\|_2$. Equality is attained by choosing
$$
 p_i=\sqrt{\frac{|\widehat r_i|}{\|\widehat r\|_1}},
 \qquad q_i=p_i e^{i\arg\widehat r_i},
$$
with arbitrary phases at zero coordinates. Then $p,q$ are unit, $w=\widehat r/\|\widehat r\|_1$, and suitable unitaries send $v$ to $p$ and $y$ to $q$. This proves (3).

Finally $\|\ell\|_2\le1$, $\|r\|_1\le1$ and $\|r\|_1/\|r\|_2\le\sqrt n$ by Cauchy–Schwarz. Equality in the bound $\sqrt n$ occurs when
$$
 u=x=e_1,\qquad v=y=n^{-1/2}(1,\ldots,1)^T.
$$
Then $\ell=e_1$ and $r=n^{-1}(1,\ldots,1)^T$. Thus (1) fails for every $n\ge2$ already among rank-one matrices. In dimension one (1) is equality.


## Invertible inputs
**Theorem.**
For each $n\ge2$ and $0<\varepsilon<1$ there are invertible matrices $A=B\in M_n(\mathbb C)$ of condition number $1/\varepsilon$ such that every choice satisfying (2) requires
$$
 C\ge\frac{\sqrt n}{(1+(n-1)\varepsilon^2)\sqrt{1+(n-1)\varepsilon^4}}.
\tag{4}
$$
In particular $\varepsilon=1/n$ requires $C\ge(1-o(1))\sqrt n$. In dimension two one can choose real invertible inputs for which $C\ge\sqrt{34}/5>1$.

**Proof.**
Let $F_n$ be the normalized Fourier unitary with $(j,k)$ entry $n^{-1/2}\exp(2\pi i(j-1)(k-1)/n)$, and put $v=n^{-1/2}(1,\ldots,1)^T$. Its first row is $v^*$. Define $D=\operatorname{diag}(1,\varepsilon,\ldots,\varepsilon)$ and $A=B=DF_n$. The singular values of $A$ are $1,\varepsilon,\ldots,\varepsilon$, and
$$
 |A|=F_n^*DF_n=\varepsilon I+(1-\varepsilon)vv^*.
$$
After arbitrary unitary conjugations, the two absolute values have the forms $\varepsilon I+(1-\varepsilon)pp^*$ and $\varepsilon I+(1-\varepsilon)qq^*$ with unit vectors $p,q$. Their Schur product $Y$ expands as
$$
\begin{aligned}
 Y={}&\varepsilon^2I
 +\varepsilon(1-\varepsilon)
     \bigl(\operatorname{diag}(|p_i|^2)+\operatorname{diag}(|q_i|^2)\bigr)\\
 &+(1-\varepsilon)^2(p\circ q)(p\circ q)^*.
\end{aligned}
$$
Each diagonal term has expectation $1/n$ along $v$, and
$|v^*(p\circ q)|\le\|p\circ q\|_1/\sqrt n\le1/\sqrt n$.
Therefore
$$
 v^*Yv\le\varepsilon^2+\frac{2\varepsilon(1-\varepsilon)+(1-\varepsilon)^2}{n}
       =\varepsilon^2+\frac{1-\varepsilon^2}{n}.
$$

Put $X=A\circ A$. Its first row is identically $1/n$, and all entries in the other rows have magnitude $\varepsilon^2/n$. Hence
$$
 \|Xv\|_2^2\ge\frac1n,\qquad
 \|X\|_F^2=\frac{1+(n-1)\varepsilon^4}{n}.
$$
The spectral theorem gives $|X|^2\le\|X\|\,|X|$, where $\|\cdot\|$ denotes operator norm. Since $\|X\|\le\|X\|_F$, it follows that
$$
 v^*|X|v\ge\frac{\|Xv\|_2^2}{\|X\|}
 \ge\frac{1}{\sqrt n\sqrt{1+(n-1)\varepsilon^4}}.
$$
If $|X|\le CY$, comparing the expectations along $v$ gives (4). For $\varepsilon=1/n$ both denominator factors tend to one.

For $n=2$ take the real matrix
$$
 A=B=\frac1{\sqrt2}\begin{pmatrix}1&1\\\varepsilon&-\varepsilon\end{pmatrix}.
$$
This is invertible, and $X$ has rows $(1,1)/2$ and $\varepsilon^2(1,1)/2$. Its absolute value is exactly
$|X|=\sqrt{1+\varepsilon^4}\,vv^*/\sqrt2$. Thus the preceding expectation comparison strengthens to
$$
 C\ge\frac{\sqrt{2(1+\varepsilon^4)}}{1+\varepsilon^2}.
$$
At $\varepsilon=1/2$ this is $\sqrt{34}/5>1$.


## Related results and scope
The squared inequality $(A\circ B)^*(A\circ B)\le(A^*A)\circ(B^*B)$ is classical and is recorded as Corollary 1.20 of Zhan's book ([Zhan 2002](https://doi.org/10.1007/978-3-540-45421-2_3)). Zhan ([Zhan 1997](https://doi.org/10.1137/S0895479896309645)) also proves a weak singular-value submajorization inequality, reproduced as Theorem 3.6 in the book. These do not assert the unsquared absolute-value comparison with unitary orbits.

The rank-one identity $pp^*\circ qq^*=(p\circ q)(p\circ q)^*$ is elementary and appears, for instance, in Khare's rank-one example ([Khare 2021](https://doi.org/10.1090/proc/15555), Example 1.14); his Theorem A concerns a different sharp positive-semidefinite lower bound. Qiu and Zhan ([Qiu–Zhan 2007](https://doi.org/10.1016/j.laa.2006.10.019), Theorem 5) characterize the span of entrywise products of ranges of positive semidefinite matrices. Li ([Li 1998](https://doi.org/10.1016/S0024-3795(97)10088-X)) considers minimization of unitarily invariant norms of Schur products with unitary matrices, and Horn and Zhang ([Horn–Zhang 2010](https://journals.uwyo.edu/index.php/ela/article/view/719)) address the comparison of spectral radii of Hadamard and ordinary products. The Heinz-type questions of Zhan's 2000 paper are also distinct, including the conjecture answered by Audenaert ([Audenaert 2007](https://arxiv.org/abs/math/0609130v2)). 

The additional content here is the exact orbit optimization (3) and the growing necessary factor for invertible inputs, proving the failure of the original Loewner-order question. These results constitute one linked question, not answers to the separate singular-value Question 3.13. We do not determine the sharp factor over all matrix pairs.

## AI Usage
OpenAI Dot developed the counterexample, the quantitative bounds, and the exposition.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, the mathematical proof, and related literature.
