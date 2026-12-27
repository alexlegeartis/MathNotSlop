::: slopquestion
Is the discrepancy between the fresh-pair and first-duplicate color laws uniformly below one, and is its unique finite-alphabet maximizer (up to permutation) one large color with all other colors equal? Is there also a uniform gap below one when the two sides are sampled in deterministic alternation from an identical color law?
:::

Let $p=(p_i)$ be a probability distribution on a finite or countable set of colors. In method M1, draw two independent colors at each round until they match, returning $X$. In M2, draw successive independent colors until the first duplicate, returning its color $Y$. Put $$q_i=\mathbb P(X=i)=p_i^2/\sum_j p_j^2,\qquad
 D(p)=d_{\rm TV}(X,Y).$$ The source [@ad] already proves the small-alphabet cases and a limiting curve for one large color with a diffuse remainder. We use its exact Poisson embedding, not a new approximation.

# 1. The sharp finite-alphabet shape {#the-sharp-finite-alphabet-shape .unnumbered}

For $n\ge1$ and $r>1$, define $$p^{(n,r)}=\frac{(r,1,\ldots,1)}{r+n},\qquad
 F_n(r)=\frac{nr^2(r-1)}{r^2+n}\int_0^\infty
 t^2(1+t)^{n-1}e^{-(n+r)t}\,dt .$$ We prove that $F_n$ has a unique positive maximum at an interior $r_n>1$, and that $p^{(n,r_n)}$, modulo relabeling, is the unique maximizer of $D$ among laws on at most $n+1$ colors. The $n=0$ case is immediate.

Embed M2 in a rate-one Poisson stream with marks $p_i$. Splitting produces independent Poisson color streams; their second-arrival times have gamma laws of shape two and rates $p_i$. The winning color is unchanged by rescaling all rates. Set $x_i=p_i/\sqrt{\sum_jp_j^2}$, so $\sum_i x_i^2=1$. In the scaled time, let $T_i$ be independent second-arrival times at rates $x_i$, with $T_i=\infty$ for zero rates. Their survival and hazard functions are $$S_i(t)=e^{-x_it}(1+x_it),\qquad
 h_i(t)=\frac{x_i^2t}{1+x_it}.$$ For a group $G$, its first second-arrival time $T_G=\min_{i\in G}T_i$ has hazard $H_G=\sum_{i\in G}h_i$ and survival $\exp(-\int_0^t H_G(s)\,ds)$. This holds also for countable groups by monotone products and Tonelli, since $H_G(t)\le t\sum_{i\in G}x_i^2\le t$. A group with positive mass has a finite minimum almost surely, and ties have probability zero. Disjoint groups are independent.

Write $S(t)$ for survival of the overall minimum. For $x_i>0$, $$\frac{\mathbb P(Y=i)}{q_i}
 =\int_0^\infty \frac{t S(t)}{1+x_it}\,dt .$$ It is strictly decreasing with $x_i$; the integral is finite by domination by the survival of any one positive-rate color, and $S(t)>0$ at finite $t$. If $D(p)>0$, let $B=\{i:q_i>\mathbb P(Y=i)\}$, $A=B^c$, $b=\sum_{B}x_i^2$, and $a=1-b$. Then $0<a,b<1$, $B$ contains the largest rates, and $$D(p)=b-\mathbb P(T_B<T_A).$$ For a fixed $t>0$, $f_t(z)=z/(1+t\sqrt z)$ is strictly concave for $z\ge0$, with $f_t(0)=0$, as is seen from $f_t''(z)=-t(3+t\sqrt z)/(4\sqrt z(1+t\sqrt z)^3)<0$ for $z>0$. Concentrating all of $B$'s squared mass in one color reduces its total hazard: $$H_B(t)\ge\frac{bt}{1+t\sqrt b}.$$ Indeed each denominator is at most $1+t\sqrt b$; strict inequality holds if $B$ has two or more positive rates. Padding $A$ with zeros to $n$ colors and applying Jensen yields $$H_A(t)\le\frac{at}{1+t\sqrt{a/n}},$$ strict unless those $n$ rates are identical and positive.

Let $T'_B,T'_A$ be independent group times with these respective replacement hazards. The hazard inequalities give $T_B\le_{\rm st} T'_B$, $T'_A\le_{\rm st}T_A$. Independent quantile couplings, or conditioning on the opposing time, imply $$\mathbb P(T_B<T_A)\ge\mathbb P(T'_B<T'_A);$$ strict if either group hazard inequality is strict. For example, when the $B$ inequality is strict its survival is strictly smaller at every positive time, and conditioning on $T'_A>0$ gives a strict comparison. The other comparison is analogous.

Since $B$ contains a largest rate, $b\ge\max_i x_i^2\ge1/(n+1)$; equality in the last bound would mean a uniform law and zero discrepancy. Hence $b>1/(n+1)$ when $D>0$. The replacement has one larger rate $\sqrt b$ and $n$ equally small rates $\sqrt{a/n}$, equivalent to $p^{(n,r)}$ with $r=\sqrt{nb/a}>1$. Its larger color is precisely the positive-TV group by the strictly decreasing ratio above and conservation of total probability. Its M1 mass is $b$, so its discrepancy is $b-\mathbb P(T'_B<T'_A)$. Thus it improves or leaves unchanged the original discrepancy, with equality only if $p$ already has this form. A uniform or one-color law with $D=0$ cannot be maximal when $n\ge1$.

Use rates $r,1,\ldots,1$ for that family. Its total survival is $e^{-(n+r)t}(1+rt)(1+t)^n$, and $b=r^2/(r^2+n)$. Writing the discrepancy as $b\mathbb P(A\text{ wins})-(1-b)\mathbb P(B\text{ wins})$, the hazard difference is $$\frac{nr^2}{r^2+n}t\left(\frac1{1+t}-\frac1{1+rt}\right)
 =\frac{nr^2(r-1)}{r^2+n}\frac{t^2}{(1+t)(1+rt)} .$$ Multiplying by survival and integrating proves $D(p^{(n,r)})=F_n(r)$. In particular $F_n>0$ for $r>1$, $F_n(1)=0$, and $F_n(r)\to0$ as $r\to\infty$ (the integral is $O_n(r^{-3})$ by polynomial expansion and the prefactor is $O_n(r)$).

# 2. Why the scalar optimum is unique {#why-the-scalar-optimum-is-unique .unnumbered}

We first record an elementary inequality. For the potentials used below let $M_j=\int_0^\infty t^j e^{-V(t)}\,dt$ and $\mu,\sigma^2$ be the mean and variance under density $t^2e^{-V(t)}/M_2$. Both potentials are convex and have all these finite moments, and integration by parts gives $$(j+1)M_j=\int_0^\infty t^{j+1}V'(t)e^{-V(t)}\,dt.$$ The ratio $(j+1)M_j/M_{j+1}$ is nondecreasing in $j$, since biasing a distribution by $t$ raises the mean of the nondecreasing $V'$ (the covariance of two increasing functions is nonnegative). Thus $4M_3/M_4\ge3M_2/M_3$ and $$\sigma^2\le\mu^2/3.$$ For $F_n$ take $V(t)=(n+r)t-(n-1)\log(1+t)$ and differentiate the integrals, giving $\mu'(r)=-\sigma^2$. The logarithmic derivative is $A_n(r)-\mu(r)$, where $$A_n(r)=\frac1{r-1}+\frac{2n}{r(r^2+n)}.$$ Write $u=1/(r-1)$, $v=n/[r(r^2+n)]$. Then $$-A_n'(r)=u^2+2v^2(1+3r^2/n)>u^2+2v^2
 \ge (u+2v)^2/3=A_n(r)^2/3.$$ At every stationary point $A_n=\mu$, so $(\log F_n)''=A_n'+\sigma^2<0$. Every stationary point is a simple strict maximum, with its derivative crossing from positive to negative. By the positive interior values and zero limits at both ends a maximum exists. There cannot be two such crossings without another zero not crossing from positive to negative. Hence the critical point is unique and the scalar function is strictly unimodal. This and the strict equality conditions answer Conjectures 2 and 3.

# 3. The exact universal constant {#the-exact-universal-constant .unnumbered}

For $c>0$ put $$\ell(c)=\frac{c^3}{1+c^2}\int_0^\infty t^2e^{-ct-t^2/2}\,dt.$$ For any discrete law with positive discrepancy the same $B$ bound holds, whereas $H_A(t)<at$, strictly for every $t>0$ since $a>0$. Use a single replacement gamma time at rate $\sqrt b$ for $B$, and an independent replacement time with hazard $at$ for $A$. Rescale so $A$ has hazard $t$ and $B$ rate $c=\sqrt{b/a}$. The same strict competing-hazard comparison and cancellation now yield $D(p)<\ell(c)$, with $$\ell(c)=\frac{c^2}{1+c^2}-\int_0^\infty c^2t e^{-ct-t^2/2}\,dt$$ (the source's limiting curve, not a new formula for that curve). Conversely, take one color of rate $c$ and $n$ rates $1/\sqrt n$ and normalize to a probability vector. For sufficiently large $n$ the first color is larger, $b=c^2/(1+c^2)$, and $A$ has hazard $t/(1+t/\sqrt n)$, increasing to $t$. Conditioning on the fixed $B$ time gives convergence of the discrepancies to $\ell(c)$. Thus the universal supremum is $\max_{c>0}\ell(c)$.

For uniqueness, $\ell(c)>0$ and $\ell(c)\to0$ at both endpoints: at zero use $\ell(c)\le c^2/(1+c^2)$, at infinity use the integral bound $2/c^3$. Its log derivative is $A_\infty-\mu$ with $V(t)=ct+t^2/2$ and $A_\infty=1/c+2/[c(1+c^2)]$. The same calculation with $u=1/c,\ v=1/[c(1+c^2)]$ gives $-A_\infty'>A_\infty^2/3$, hence a unique maximizer $c_*$. Since $\ell(c_*)<c_*^2/(1+c_*^2)<1$, this proves Conjecture 1 and the exact universal constant proposed in the source's Eq. (17). Its reported numerical value is $0.1832000624087106\ldots$. No discrete law attains it: whenever $D>0$, the dust hazard comparison is strict.

The maxima $F_n(r_n)$ strictly increase: take $c=r_n/\sqrt n$, retain the single rate $c$, and replace the $n$ small rates by $n+1$ equal rates $1/\sqrt{n+1}$. The squared group masses remain fixed and the small group's hazard strictly increases. The maxima therefore converge to $\ell(c_*)$ by the construction above. As $F_n(r_n)\le\ell(r_n/\sqrt n)\le\ell(c_*)$, the endpoint limits and strict unique maximum imply $r_n/\sqrt n\to c_*$. Equivalently $\sqrt n\,p_0^{(n,r_n)}\to c_*$. This supplies the global extremality and compactness conclusions discussed in the source.

# 4. Alternating left/right matching {#alternating-leftright-matching .unnumbered}

We now use the source's actual alternating scheme. Let $L_1,R_1,L_2,R_2,\ldots$ have independent colors, each from the *same* law $p$. M2 returns the first color observed on both sides. M1 samples independent fresh left/right pairs until a match, so $q_i=p_i^2/S$, $S=\sum p_i^2>0$. Choose $B$ attaining the positive total variation difference, $b=\sum_Bq_i$, $A=B^c$, and $m=\lfloor S^{-1/2}\rfloor\ge1$. Then $1/4\le m^2S\le1$. Continue sampling past a match if needed, and count cross matches among the first $m$ left and $m$ right draws: $$Z_B=\sum_{i,j=1}^m {\bf1}_{\{L_i=R_j\in B\}}.$$ Its mean is $m^2 bS\ge b/4$. For the second moment, partition ordered pairs of indicators according to whether both indices, exactly one, or neither coincide. This gives $$\mathbb E Z_B^2=m^2bS+2m^2(m-1)\sum_{u\in B}p_u^3
  +m^2(m-1)^2(bS)^2\le4$$ using $\sum_up_u^3\le S^{3/2}$ and $m\sqrt S\le1$. Cauchy--Schwarz yields $\mathbb P(Z_B>0)\ge b^2/64$; also $\mathbb P(Z_A>0)\le1-b$. The event $Z_B>0,\ Z_A=0$ guarantees that the first alternating match belongs to $B$, regardless of the order among matches within the sample block. Therefore $$\mathbb P(Y\in B)\ge b^2/64-(1-b).$$ If $b\le255/256$, its TV contribution is at most $255/256$. Otherwise $b^2>1/2$ and $1-b<1/256$, so $\mathbb P(Y\in B)>1/256$, again giving the uniform bound $$\boxed{\sup_p D(p,p)\le255/256<1.}$$ This proves Conjecture 4 for finite and countable laws, without substituting a random interleaving for deterministic alternation. We do not obtain the sharp value in Conjecture 5. The common-law assumption is essential; the heterogeneous case already has supremum one in [@ad].

# Historical scope {#historical-scope .unnumbered}

The original paper provides the Poisson embedding, small cases, and limiting scalar curve. The new comparison establishes the exact finite and universal extrema, uniqueness, and a distinct uniform bound for the alternating common-law model. The more general sharp alternating constant is not claimed.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the strict group-hazard comparisons, finite and limiting scalar unimodality arguments, and alternating-pair second-moment bound; it checked the original source and searched the modern literature and solution catalogues. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original conjecture scope, competing-hazard comparisons and strict equality cases, the moment-ratio argument and the alternating-sampling second-moment bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
