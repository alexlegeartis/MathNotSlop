# The question

Fix nonempty metric spaces $(X_i,d_i)$, $i\in I$, and $X=\prod_i X_i$. A function $f:[0,\infty)^I\to[0,\infty)$ is *metric preserving* if $d_f(x,y)=f((d_i(x_i,y_i))_i)$ is a metric for *every* such family. On the fixed $X$ let $\mathcal L(X)$ consist of the topologies of all $d_f$, ordered by inclusion. Doboš (Doboš 1995, 133) wrote:

> A characterization of the lattice of topologies $\mathcal T_f$ on an infinite products of metric spaces is an open question.

For finite $I$, he had identified $\mathcal L(X)$ with the dual of the power set of the nondiscrete coordinates (Doboš 1982, Theorem 2.8). Singletons may be omitted: restriction of a metric preserver to the remaining coordinates is a metric preserver, and it extends back by taking the maximum with the discrete gauge on the omitted coordinates.

# An order model from radial distance spectra

Let $P=(\mathbb Z\cup\{-\infty\})^I$, ordered coordinatewise. Write $o$ for its bottom, $p\vee q$ for maximum and $Sp=p+1$, fixing $-\infty$. Put $\ell(t)=\lceil\log_2t\rceil$ for $t>0$, $\ell(0)=-\infty$. At each $x\in X$ the input to the classification is $$R_x=\prod_{i\in I}\{\ell(d_i(x_i,y)):y\in X_i\}.$$ A *tower* consists of downsets $U_n\subset P$ ($n\ge0$) satisfying $$U_0=P,\qquad \bigcap_{n\ge0}U_n=\{o\},\qquad
 p,q\in U_{n+1}\Longrightarrow S(p\vee q)\in U_n .$$ In particular $U_{n+1}\subset U_n$. Put $U\preceq V$ if for every $x$ and $n$ there is $m$ such that $V_m\cap R_x\subset U_n$. Identify towers when each precedes the other.



**Theorem 1**. *The quotient order of towers is $\mathcal L(X)$. Join and meet are given by $$(U\sqcup V)_n=U_n\cap V_n,\qquad
 (U\sqcap V)_n=\{p\vee q:p\in U_n,\ q\in V_n\}.$$ These operations make $\mathcal L(X)$ a distributive lattice.*





*Proof.* Apply $\ell$ coordinatewise and put $E(p)_i=2^{p_i}$, with $2^{-\infty}=0$. For a tower, $C_n=\{u:\ell(u)\in U_n\}$ are downsets in $[0,\infty)^I$ and $C_{n+1}+C_{n+1}\subset C_n$, since $\ell(a+b)\le S(\ell(a)\vee\ell(b))$. Define $$f(u)=\inf\left\{\sum_j 2^{-n_j}:u\le\sum_j u_j,\ \ u_j\in C_{n_j},
                \text{ finite sums}\right\}.$$ It is finite, isotone and subadditive. We have $\{f<2^{-n}\}\subset C_n\subset\{f\le 2^{-n}\}$: in any representation of cost $<2^{-n}$, replace two equal weights by one double weight, adding their vectors. The remaining weights are distinct, of levels $>n$; sum from the largest level downward, inserting zeros in missing levels. The sum lies in $C_n$. Since $\bigcap C_n=\{0\}$, $f$ is positive off zero, and hence is metric preserving by coordinatewise triangle inequalities. The realized traces of the $U_n$ are therefore a neighborhood base at each $x$.

Conversely, let $h$ preserve metrics. The triangle-triple test (Borsík and Doboš 1981; Doboš 1982) gives $h(a+b)\le h(a)+h(b)$ and $h(a)\le 2h(b)$ when $a\le2b$. Thus $g(u)=\sup_{v\le u}h(v)$ satisfies $h\le g\le2h$. It is isotone and subadditive: split $v\le a+b$ as $v\wedge a+(v-v\wedge a)$. Set $U_0=P$ and $U_n=\{p:g(E(p))<4^{-n}\}$ for $n\ge1$. Since $E(S(p\vee q))\le2E(p)+2E(q)$ this is a tower. Since $u\le E(\ell(u))\le2u$, it gives the original topology. Comparing the two neighborhood bases at each $x$ proves the order assertion; the comparison index may depend on $x$.

Levelwise intersections give joins. Write $A*B=\{p\vee q:p\in A,q\in B\}$ for downsets. The $U_n*V_n$ are downsets (restrict both terms to a smaller label by taking minima) and obey the shift rule. Their intersection is $\{o\}$: for any label nontrivial in coordinate $i$, its restriction to $i$ is eventually absent from both towers, so the label is eventually absent from their product. To prove the meet property, take a common lower tower $W$. At fixed $x$, choose $m$ so that both $U_m\cap R_x$ and $V_m\cap R_x$ are in $W_{n+1}$. A realized $r=p\vee q$ from $U_m*V_m$ splits along $A=\{i:p_i\ge q_i\}$: keep its coordinates on $A$ in one label and on $I\setminus A$ in the other, replacing the rest by $-\infty$. Both labels still belong to $R_x$, by resetting coordinates to $x_i$. They lie respectively in $U_m$ and $V_m$, so their maximum is in $W_n$. This proves greatestness. Finally $$U_n\cap(V_n*W_n)\subset (U_n\cap V_n)*(U_n\cap W_n),$$ and the reverse inclusion holds with $n+1$ on the right, since two members of $U_{n+1}$ have maximum in $U_n$. Thus the distributive law holds in the quotient. ◻



The meet here is internal to $\mathcal L(X)$. On $\mathbb R^2$ the ordinary-times-discrete topology and the discrete-times-ordinary topology have ordinary product as their internal meet. Both, however, contain the complement of $\{(1/n,1/n):n\ge1\}$, which is not product-open at the origin.

# Extremes and cardinality



**Theorem 2**. *The discrete topology is greatest. A least topology exists exactly when the number $\kappa$ of nonsingleton factors is at most countable; it is then the product topology. If $\kappa$ is infinite, $\mathcal L(X)$ has cardinality $2^{2^\kappa}$ and contains a sublattice isomorphic to the power set of a set of size $2^\kappa$.*





*Proof.* The discrete gauge gives the top. Each coordinate projection is continuous by the positive isotone gauge $g$ above: a displacement of at least $r$ in coordinate $i$ has cost at least $g(re_i)>0$. For countably many factors the usual summably weighted bounded product metric realizes the bottom. For uncountably many, fix $x$ and choose $y^i$ differing from $x$ at $i$ alone. For any proposed least $\tau_f$, some $\varepsilon>0$ and distinct $i_n$ have $d_f(x,y^{i_n})\ge\varepsilon$ for all $n\ge1$. The metric preserver $u\mapsto\sup_i w_i\min(1,u_i)$ with $w_{i_n}=1/n$ and all other $w_i=1$ makes $y^{i_n}\to x$, contrary to leastness.

Identify the effective index set with $\kappa\times\mathbb N_{\ge1}$. In each factor choose two points at distance $a_i>0$, designate the first the basepoint, and write $\pi(\alpha,n)=\alpha$. For an ideal $J$ of subsets of $\kappa$ (a lower family closed under finite unions and containing $\varnothing$, possibly improper) put $$b(u)=\sup_{i=(\alpha,n)} 2^{-n}\min(1,u_i/a_i),\qquad
 f_J(u)=\max\{b(u),\mathbf1_{\pi(\operatorname{supp}u)\notin J}\}.$$ These are isotone, subadditive and positive off zero. Inclusions of ideals reverse inclusions of topologies. Conversely, for $A\subset\kappa$, switch from the first to the second point on $A\times\{n\}$ and nowhere else. As $n\to\infty$, the resulting sequence tends to the basepoint in $\tau_{f_J}$ precisely when $A\in J$.

This anti-embedding preserves lattice operations. The maximum of $f_J$ and $f_K$ is $f_{J\cap K}$. For the meet, if $z_n\to x$ in $\tau_{f_{J\vee K}}$, eventually the projected support of the displacement is covered by $A_n\cup B_n$, where $A_n\in J$ and $B_n\in K$. Split off the coordinates in $\pi^{-1}(A_n)$ by resetting complementary coordinates to $x_i$; the two sequences of pieces converge in $\tau_{f_J}$ and $\tau_{f_K}$ respectively because both have $b$-cost going to zero. A common lower topology in $\mathcal L(X)$ sees both converge, so subadditivity of its gauge implies $z_n\to x$. All topologies concerned are metrizable.

To see the Boolean sublattice explicitly, on the set of all pairs $(F,t)$ with $F\subset\kappa$ finite and $t:F\to\{0,1\}$, of cardinality $\kappa$, let $$D_s=\{(F,s|_F):F\subset\kappa\text{ finite}\}\qquad(s\in\{0,1\}^\kappa).$$ No $D_s$ is contained in the union of finitely many $D_t$ with $t\ne s$: choose $F$ distinguishing all of them from $s$. Let $J_0$ be generated by $D_s\cap D_t$ for $s\ne t$, and set $J_H=\langle J_0,\{D_s:s\in H\}\rangle$ for $H\subset\{0,1\}^\kappa$. Then $D_s\in J_H$ precisely when $s\in H$: in each mixed pair of a finite cover one may select a factor different from $s$. Unions of $H$ give joins of ideals; distributing intersections of finite covers gives $J_H\cap J_K=J_{H\cap K}$, because every mixed intersection is already in $J_0$. This gives the asserted Boolean sublattice (its bounds are relative), reversing order once more by complementation if desired. Finally the effective profile cone has cardinality $2^\kappa$, so the number of real-valued functions on it is at most $2^{2^\kappa}$. ◻



# Related Work

Borsík and Doboš (Borsík and Doboš 1981) characterize the functions preserving all metric products and determine when a given one induces the ordinary product topology. Doboš (Doboš 1982) classifies the finite-index lattice and shows by example why individual coordinate tests no longer suffice on an infinite index set. Dovgoshey, Petrov and Kozub (Dovgoshey, Petrov, and Kozub 2012) study extension of isotone product functions in finite dimensions. Our classification is of the topologies, not of individual metrics: it uses the distance spectra realized at each basepoint, and a coordinate partition realizes the meet even when the factors are not homogeneous. The dyadic metrization argument itself is classical.

# AI Usage

OpenAI Dot developed the tower representation, the common-basepoint splitting argument and the ideal construction for the sharp lower bound.

# AI Reviewers

An independent OpenAI Dot review checked the dyadic carry argument, the order on realized radial spectra, the internal meet and distributivity, the absent least element for uncountably many effective coordinates, and the Boolean sublattice construction. No human or proof-assistant verification is claimed.





Borsík, Ján, and Jozef Doboš. 1981. “On a Product of Metric Spaces.” *Mathematica Slovaca* 31: 193–205. <https://dml.cz/dmlcz/136266>.





Doboš, Jozef. 1982. “On a Certain Lattice of Topologies on a Product of Metric Spaces.” *Mathematica Slovaca* 32: 397–402. <https://dml.cz/dmlcz/130239>.





———. 1995. “A Survey of Metric Preserving Functions.” *Questions and Answers in General Topology* 13: 129–34. <https://web.science.upjs.sk/jozefdobos/wp-content/uploads/2012/02/1995.pdf>.





Dovgoshey, O., E. Petrov, and G. Kozub. 2012. “Metric Products and Continuation of Isotone Functions.” <https://arxiv.org/abs/1203.0257>.




