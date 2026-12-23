# The two conjectures

For $2\le i\le n-1$, write $w_i=w_i(n)$ for the number of $w\in S_n$ with $\{j:w_{j-1}>w_j>w_{j+1}\}=\{i\}$. On p. 13 of both arXiv versions, Zhu (Zhu 2019a) poses the following: $$\begin{aligned}
&(-1)^i(w_i-w_{i+1})>0
&&\text{if } 2\le i<\lceil n/2\rceil \quad\text{(Conjecture 6.2)},\\
&(-1)^i\left(\frac{w_i}{w_{i+1}}-\frac{w_{i+2}}{w_{i+3}}\right)>0
&&\text{if } i<\lceil n/2\rceil-1 \quad\text{(Conjecture 6.3)}.
\end{aligned}$$ The Yau Prize manuscript (Zhu 2019b) numbers the first assertion 6.4 and phrases the second, as 6.5, as the strict decrease of the absolute deviations of the two ratios from $1$.



**Theorem 1**. *Conjecture 6.2 holds. Conjecture 6.3 and its Yau version hold everywhere in their printed ranges except at $(n,i)=(7,2)$, where $$(w_2,w_3,w_4,w_5)=(426,363,462,363).$$*



# Splitting at the double descent

Take independent uniform variables on $[0,1]$. Given terminal value $x$, let $a_h(x),b_h(x)$ be the probabilities that a word of length $h+1$ avoids double descents and ends in an ascent, respectively a descent. For length one put $a_0=1,b_0=0$. Appending a value gives $$a_{h+1}(x)=\int_0^x(a_h+b_h)(y)\,dy,\qquad
b_{h+1}(x)=\int_x^1a_h(y)\,dy. \tag{1}$$ Define $K(x,y)=(x+y-1)_+$ and $\mathcal B(F,G)=\int_0^1\int_0^1 K(x,y)F(x)G(y)\,dx\,dy$. In particular $\mathcal B$ is symmetric and $|\mathcal B(F,G)|\le
\|F\|_\infty\|G\|_\infty/6$.

Put $h=i-2$ and $\ell=n-i-1$. Split at the middle entry of the required triple. The left block ends at $x$ in an ascent, if it has an edge. The right block starts with an ascent from $1-y$, if it has an edge; reverse-complement turns this into an ending ascent at $y$. These boundary conditions rule out the two adjacent extra double descents. The middle entry is anywhere between $1-y$ and $x$. The interiors of both blocks must avoid double descents. Thus $$w_i(n)/n!=\mathcal B(a_h,a_\ell). \tag{2}$$ In particular $w_i=w_{n+1-i}$ by symmetry, and $w_i>0$ for admissible indices (for instance use one decreasing block of length three in an otherwise increasing direct sum of singleton blocks).

# Two positive profiles

Let $A(z,x)=\sum_{h\ge0}a_h(x)z^h$, and $D$ be the corresponding series for $b_h$. By (1), $A_x=z(A+D)$, $D_x=-zA$, $A(z,0)=1$ and $D(z,1)=0$. With $\omega=\sqrt3/2$ and $r=2\pi/(3\sqrt3)$ this gives $$A(z,x)=e^{zx/2}\frac{\cos(\omega z(1-x)+\pi/6)}{\cos(\omega z+\pi/6)}.$$ The possible poles are at $r(1+3j)$, $j\in\mathbb Z$. For $s=r,-2r$, the principal fraction is $g_s(x)/(1-z/s)$, where $g_s(x)=e^{sx/2}\sin(\omega sx)/(\omega s)$. Put $g=g_r$, $v=g_{-2r}$, $q=-1/2$, $X_h=r^h a_h$ and $Z_h=g+q^h v$. Then $$\|X_h-Z_h\|_\infty\le 100\cdot 3^{-h}. \tag{3}$$ Indeed, on $|z|=3r$, if $|\operatorname{Im}z|\ge1/3$ the denominator has modulus at least $\sinh(\omega/3)>1/4$. Otherwise $||\operatorname{Re}z|-3r|\le 1/(27r)<1/20$, and the bound is at least $\sqrt3/2-1/20>1/4$. The numerator has modulus at most $e^\pi<24$, and the principal fractions have moduli at most $1$ and $2$ because $\|g\|_\infty\le2,\|v\|_\infty\le1$. The analytic remainder has modulus below $100$ on the circle, so Cauchy’s estimate gives (3). We also have $\|X_h\|_\infty\le4$ for every $h$: use $a_h\le1,r<5/4$ for $h\le4$ and (3) thereafter; $\|Z_h\|_\infty\le3$.

Write $a=\mathcal B(g,g),c=\mathcal B(g,v),e=\mathcal B(v,v)$. Both $g$ and $v$ are positive on $(0,1]$; on $[1/2,1]$ we have $g>2/5$ and $v>1/12$. For the latter, use $\sin(2\pi x/3)\ge\sqrt3/2>3/4$, $e^{-r}>1/4$, and $2\pi/3<9/4$. The integral of $K$ over $[1/2,1]^2$ is $1/8$, so $a>1/50$, $1/240<c\le1/3$, and $0<e\le1/6$. Set $b(h,\ell)=\mathcal B(X_h,X_\ell)$. At fixed $n$ it differs from $w_i$ by the same constant factor for every $i$. Its two-pole approximation is $$\mathcal B(Z_h,Z_\ell)=a+c(q^h+q^\ell)+e q^{h+\ell},\qquad
 |b(h,\ell)-\mathcal B(Z_h,Z_\ell)|
 \le \frac{400\cdot3^{-h}+300\cdot3^{-\ell}}{6}. \tag{4}$$

# Uniform signs

For alternation, the stated range implies $\ell-h\ge2$. The difference between the two approximations at $(h,\ell)$ and $(h+1,\ell-1)$ is $c(1-q)(q^h-q^{\ell-1})$, which has sign $(-1)^h$ and modulus at least $2^{-h}/1024$. The error in the difference is at most $156\cdot3^{-h}$ by (4). This is strictly smaller when $h\ge30$.

For ratios, the stated range with $i\ge2$ implies $\ell-h\ge4$. Let $b_u=b(h+u,\ell-u)$ for $u=0,1,2,3$. The question is the sign of $b_0b_3-b_1b_2$. In (4) the constant part $A_0=a+e q^{h+\ell}$ is common to all four terms. For $h\ge45$ it is at least $1/64$. The part linear in $c$ of the determinant is $$A_0 c(1-q)(1-q^2)(q^h+q^{\ell-3}).$$ It has sign $(-1)^h$ and modulus at least $9\cdot 2^{-h}/(16\cdot64\cdot240)$. The part quadratic in $c$ is bounded by $8c^2 4^{-h}<4^{-h}$. Each of the four factors, both exact and approximate, is bounded by $3$, and (4) gives a total determinant error at most $1400\cdot3^{-h}$. The sum of both errors is strictly smaller than the linear part for all $h\ge45$. The inequalities at the two cutoffs are rational and checked in the verifier. In both arguments $(-1)^h=(-1)^i$.

# Exact boundary checks

Let $G_j=\mathcal B(X_j,g)$. The supplied verifier proves the rationally enclosed bounds $$\begin{aligned}
 (-1)^h(G_h-G_{h+1})&>2^{-h}/1024 &&(0\le h<30),\\
 (-1)^h(G_hG_{h+3}-G_{h+1}G_{h+2})&>2^{-h-14} &&(0\le h<45).
\end{aligned}$$ By (3), $\|X_j-g\|_\infty\le2\cdot2^{-j}$ for $j\ge12$. In the first comparison the replacement of the right profiles by $g$ costs at most $1000\cdot2^{-\ell}$ when $\ell\ge60$, which is strictly below the margin. In the second each factor changes by at most $(4/3)2^{-(\ell-3)}$ when $\ell\ge70$, so the two-product error is at most $128\cdot2^{-\ell}$, again below the margin. The remaining finite ranges are $n=h+\ell+3\le91$ and $n\le116$ respectively.

For reproducibility, $g(y)=\sum_{j\ge0}e_j r^j y^{j+1}/(j+1)!$, with periodic $e_j=1,1,0,-1,-1,0$. The verifier uses $36$ terms and the uniform remainder $2(5/4)^{36}/37!$, a rational enclosure of $r$ from Machin’s formula, the exact polynomials (1), and the moment identity $$\mathcal B(x^u,y^v)=
 \frac{1}{(u+2)(v+1)}
 -\frac{1}{(u+1)(v+1)(v+2)}
 +\frac{(u+2)!v!}{(u+1)(u+2)(u+v+3)!}.$$ This gives the $30$ and $45$ strict bounds above without floating point. For the finite ranges, appending new rank $k$ to an old permutation with terminal rank $j$ creates an ascent exactly when $j<k$. Prefix sums therefore count the new ascent state, and suffix sums over old ascents count the descent state without a new double descent. The suffix sum over old descents with no hit creates the single newly possible middle index. This exact recurrence checks $1936$ and $3080$ comparisons; only the indicated ratio fails. The small counterexample is also checked by direct enumeration.

For the Yau version, the two ratios lie on the same side of $1$ by alternation, except that the second may equal $1$. At the last allowable position in even length it is $1$ by symmetry. In odd length the last second ratio is the reciprocal of the preceding opposite-parity ratio by $w_i=w_{n+1-i}$, so it lies on the same side. Thus the two versions have precisely the same comparisons for $i\ge2$. The literal $i=1$ case has first ratio zero: the signed inequality is immediate, and the absolute comparison follows from alternation for $n\ge7$, symmetry for $n=6$, and $0<w_3(5)<2w_4(5)$ by direct enumeration.

# Related work

Hänni (Hänni 2020), Section 5.2, proves the first three alternating comparisons for sufficiently large $n$, using first rather than middle positions of the triple. The avoidance generating functions and corresponding spectral poles are classical (Elizalde and Noy 2003; Ehrenborg, Kitaev, and Perry 2011). The finite exact sign theorem and unique-exception statement here are about the spatial profile of a single prescribed occurrence, not the total count of pattern avoiders or the asymptotic statements already proved by Hänni.

# AI Usage

An OpenAI research agent developed the split kernel, two-pole estimates, and exact rational and integer verifier for this note.

# AI Reviewers

A separate OpenAI agent independently checked the primary statements, the pole and remainder estimates, the uniform and boundary arguments, and replayed the exact verifier.

Part of SLOP: <https://mathnotslop.github.io/>.





Ehrenborg, Richard, Sergey Kitaev, and Peter Perry. 2011. “A Spectral Approach to Consecutive Pattern-Avoiding Permutations.” *Journal of Combinatorics* 2 (3): 305–53. <https://doi.org/10.4310/JOC.2011.v2.n3.a1>.





Elizalde, Sergi, and Marc Noy. 2003. “Consecutive Patterns in Permutations.” *Advances in Applied Mathematics* 30: 110–25. <https://doi.org/10.1016/S0196-8858(02)00527-4>.





Hänni, Kaarel. 2020. “Asymptotics of Descent Functions.” <https://arxiv.org/abs/2011.14360>.





Zhu, Christopher. 2019a. “Enumerating Permutations and Rim Hooks Characterized by Double Descent Sets.” <https://arxiv.org/abs/1910.12818>.





———. 2019b. “Enumerating Permutations and Rim Hooks Characterized by Double Descent Sets.” <https://www.yau-science-awards.org/upload/201911/10/201911101336161805.pdf>.




