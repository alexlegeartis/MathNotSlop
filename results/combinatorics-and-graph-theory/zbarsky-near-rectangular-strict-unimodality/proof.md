# The question

Let $G_\lambda(q)$ count all subpartitions of $\lambda$ by size, and let $F_\lambda(q)=\sum_m a_mq^m$ count only subpartitions with distinct positive parts. Zbarsky [@zbarskyarxiv p. 13, §7, Conjecture 15] asks for eventual unimodality of $F_\lambda$ when $\lambda$ has $b\ge5$ distinct parts and $\lambda_b>(1-\epsilon_b)\lambda_1$. The journal version gives the same conjecture [@zbarsky p. 1657, §6]. This is the strict-subpartition question; his Theorem 12 concerns $G_\lambda$. The truncated staircase $\lambda=(L,L-1,\ldots,L-b+1)$ was treated by Alpoge [@alpoge].

::: theorem
**Theorem 1**. *Fix $b\ge5$. There exist $\epsilon_b>0$ and $L_b$ such that, for every partition $\lambda$ with $b$ positive parts, $L=\lambda_1\ge L_b$ and $\lambda_b\ge(1-\epsilon_b)L$, the coefficients of $F_\lambda$ are unimodal. The bounding partition need not have distinct parts. There are at most two modes, and if there are two they are adjacent. Every mode $m$ satisfies $$\left|m-\frac{bL}{2}\right|\le C_b(1+L-\lambda_b)$$ for a constant $C_b$.*
:::

# The uniform rank differences

Set $D=L-\lambda_b$ and assume $\lambda_b\ge L/2$ and $L\ge 2b$. For $1\le k\le b$, deleting the staircase $(k,k-1,\ldots,1)$ from a strict subpartition with $k$ parts gives a weakly decreasing tuple bounded by the partition $$\nu^{(k)}_i=\min_{1\le h\le i}(\lambda_h-k-1+h),\quad 1\le i\le k.$$ The running minimum is equivalent to the original bounds because the tuple is weakly decreasing. It is unnecessary for strictly decreasing $\lambda$. Thus $$F_\lambda(q)=1+\sum_{k=1}^b q^{k(k+1)/2}G_{\nu^{(k)}}(q).
 \tag{1}$$ This is the staircase decomposition behind [@zbarsky (5)].

Here is the finite rational expansion behind [@zbarsky (4)]. Write $T_{\nu,i}$ for the generating function of ordinary subpartitions of $\nu$ with the first part counted with weight $i$ and the rest with weight one. Summing the first part from the second part through $\nu_1$ yields $$T_{\nu,i}=\frac{T_{\bar\nu,i+1}-q^{i(\nu_1+1)}T_{\bar\nu,1}}
                  {1-q^i},\qquad T_{\varnothing,i}=1 ,
 \qquad G_\nu=T_{\nu,1},
 \tag{2}$$ where $\bar\nu$ deletes the first part. Each branch of the expansion has a sign, a monomial shift linear in the $\nu_i+1$, and a denominator $Q=\prod_{\ell=1}^k(1-q^{w_\ell})$. The successive $w_\ell$ start at one and then either increment or reset to one. They split into consecutive lists $(1,\ldots,h)$ of total length $k$. Therefore a nontrivial root of unity of order $d$ has pole order at most $\sum_h\lfloor h/d\rfloor\le\lfloor k/2\rfloor$.

Let $j=1$ or $2$. When $k=b$, partial fractions at the roots of unity give, for integer $s$, $$[q^s]\frac{(1-q)^j}{Q(q)}
 = \frac{(s_+)^{b-1-j}}{(b-1-j)!\prod_\ell w_\ell}
   +O_b((1+s_+)^{b-2-j}),\qquad s_+=\max(s,0).
 \tag{3}$$ Indeed, the leading principal part at one is $(\prod_\ell w_\ell)^{-1}(1-q)^{-(b-j)}$. All other poles give coefficient growth of degree at most $\lfloor b/2\rfloor-1\le b-2-j$, and all smaller terms at one also have this bound. For $s<0$ the coefficients vanish. For $k<b$ the entire coefficient is $O_b((1+s_+)^{b-2-j})$, using the same pole orders and treating any polynomial part separately. All constants are uniform over the finitely many weight lists for fixed $b$.

For $0\le m\le bL$, compare the $k=b$ term of (1) with $G_{(L,\ldots,L)}$. The weights and signs in corresponding branches of (2) are identical, and the shifts differ by $O_b(D+1)$. By (3) and the Lipschitz bound for $s_+^{b-1-j}$ on the relevant range, the coefficient difference after multiplication by $(1-q)^j$ is $O_b((D+1)L^{b-2-j})$. Every lower-$k$ term in (1) fits the same error. For the rectangle, $$G_{(L,\ldots,L)}(q)=
 \frac{\prod_{i=1}^b(1-q^{L+i})}{\prod_{i=1}^b(1-q^i)}.$$ Its numerator terms with $s$ chosen factors have shift $sL+O_b(1)$. Consequently (3) yields, uniformly in $0\le m\le bL$, $$L^{-(b-1-j)}[q^m](1-q)^jF_\lambda(q)
 =\frac{f_b^{(j)}(m/L)}{b!}+O_b((D+1)/L),
 \tag{4}$$ where $f_b$ is the density of a sum of $b$ independent uniform $[0,1]$ variables. The identification follows from the simplex inclusion--exclusion formula $$f_b(t)=\frac{1}{(b-1)!}\sum_{s=0}^b(-1)^s\binom bs(t-s)_+^{b-1}.$$

# Signs and modes

The triangular density $f_2$ strictly increases up to its center and strictly decreases thereafter inside its support. For $s\ge3$, convolution gives $f_s'(t)=f_{s-1}(t)-f_{s-1}(t-1)$. By symmetry and induction the difference is strictly positive for $0<t<s/2$ and strictly negative for $s/2<t<s$. On the left, $t$ is closer than $t-1$ to the center of $f_{s-1}$ and lies inside its support. Putting $c=b/2$ gives $$f_b''(c)=-2 f_{b-1}'(c-1)<0.$$ Choose $0<\delta<1/4$ so that $f_b''$ has a negative margin on $[c-\delta,c+\delta]$. Also $f_b'$ has strict positive and negative margins on $[1/2,c-\delta]$ and $[c+\delta,b-1/2]$, respectively. For $\epsilon_b$ sufficiently small and $L_b$ sufficiently large, (4) preserves these margins when $D\le\epsilon_b L$.

Let $d_m=a_m-a_{m-1}$, with $a_{-1}=0$. At $1\le m\le L/2$, the row caps do not constrain objects of size at most $m$. Increasing the largest part is an injection from size $m-1$ to size $m$, with the empty partition sent to $(1)$. At $m\ge(b-1/2)L$ and $L\ge4$, a strict subpartition of size $m$ must have $b$ parts and smallest part at least two. Decreasing that part by one is an injection to size $m-1$. Thus $d_m$ is nonnegative on the initial range, positive on the left compact range, strictly decreasing in the central range, negative on the right compact range, and nonpositive thereafter. This proves unimodality and the mode assertion. On the central range, the negative margin for $f_b''$ implies $|f_b'(t)|\ge c_b|t-c|$ for some $c_b>0$. Equation (4) rules out a sign ambiguity at distance greater than $C_b(D+1)$ from $cL$, after allowing one rank for rounding. This proves the stated localization.

# Scope and attribution {#scope-and-attribution .unnumbered}

The finite expansion and staircase decomposition are due to Zbarsky. His ordinary-subpartition theorem and Alpoge's truncated-staircase theorem are antecedents. The new argument is the comparison of both rank differences uniformly in a proportional neighborhood of a rectangle, with all shorter staircase terms controlled and both endpoints handled directly. No assertion is made here about Conjectures 13 or 14.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot found the proof by combining the block-denominator expansion with a uniform rectangle comparison, checked the original question and related literature, and drafted this note.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review checked the source, staircase bounds, pole orders, uniform estimates, density signs, endpoint injections, and mode bound. A separate search of the full official Left to Solve solved export (83,334 records on December 24, 2026) found no exact matching entry.
