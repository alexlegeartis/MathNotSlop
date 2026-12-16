# Pasten's question on powerful values of primitive polynomials (2013)

Posted by Alexey Kravatskiy · 16 December 2026

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

Hector Pasten proved, assuming a bounded-degree form of Vojta's conjecture, that monic polynomials over a number field with no high-multiplicity factor have only finitely many exceptions to a fixed-input test for powerful values. He deduced a uniform bound on the length of a consecutive string of powerful values. At the end of [his introduction, p. 3](https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf#page=3), he asks whether these uniform results extend to:

> non-monic polynomials under reasonable hypothesis (such as no common factor among all coefficients)

Here a polynomial over the ring of integers of a number field is **primitive** if its coefficients generate the unit ideal. Over the integers this is the usual gcd-one condition. For an element of a number field, **$\mu$-powerful** means that it is zero or every positive prime-ideal valuation is at least $\mu$; poles are unrestricted.

**Theorem.** Fix a number field $K$ and integers $n\ge\mu\ge2$. Set
$$
M=(2\mu+1)(n-\mu+2)+1.
$$
For any $M$ distinct inputs $b_1,\ldots,b_M\in K$, there is a computable finite list, modulo $\mathcal O_K^\times$, of primitive $F\in\mathcal O_K[T]$ of degree $n$ for which every irreducible factor has multiplicity less than $\mu$ and every $F(b_i)$ is $\mu$-powerful. One can also compute a uniform bound $B(K,n,\mu)$ such that any primitive degree-$n$ polynomial taking $\mu$-powerful values on a block of $B(K,n,\mu)$ consecutive integers has an irreducible factor of multiplicity at least $\mu$.

The fixed-input count is $5n+1$ for squareful values and $4n+3$ for $n$-powerful values. In the latter case, the consecutive-value conclusion is $F=a(T-\alpha)^n$ with $a\in K^\times$, $\alpha\in K$. Over $\mathbb Z$ the conclusion is $F=\pm(uT+v)^n$ for coprime integers $u,v$ with $u\ne0$. Neither fixed-input count is asserted to be optimal. The proof uses [OpenAI's effective bounded-degree truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L270).

## 1. Height inequality at the roots

Write
$$
 F=a\prod_j G_j^{m_j},\quad r_j=\deg G_j,\quad
 d=\sum_j r_j,\quad m_*=\max_j m_j,
$$
where the $G_j\in K[T]$ are distinct monic irreducibles and $a\in K^\times$. Let $L_j=K(\alpha_j)$ for one root of $G_j$, and put $\mathcal H=\sum_j r_j h(\alpha_j)$, with absolute logarithmic projective height. Thus $\mathcal H$ is the sum of the heights of the $d$ distinct geometric roots. We have $d\ge2$ and
$$
m_*\le \min(\mu-1,n-d+1).
$$
The second bound follows because $n-d=\sum_j (m_j-1)r_j\ge m_*-1$. At most $d$ of the input values are zero. From now on use $q=M-d$ of the marked inputs at which $F$ is nonzero. There are only finitely many choices of this subset.

Let $S$ consist of the archimedean places and the finite places at which a chosen mark has a pole or two chosen marks have the same residue. Apply Theorem A to $X=\mathbb P^1_K$, $D=\sum_{i=1}^q[b_i]$, $A=\mathcal O(1)$, degree bound $n$, and $\varepsilon=1/(2\mu)$. Take the standard proper projective model over $\mathcal O_{K,S}$, using the disjoint closures of the marks. Use the isomorphism $K_X+D\simeq\mathcal O(q-2)$ and the complete monomial sections, so its presented height is exactly $(q-2)h$. The proper exceptional closed set is finite and computable. For its affine points away from the marks compute a height bound from their equations (for example, choose a nonzero defining polynomial and take a coefficient bound for all its roots). Since discriminant and counting terms are nonnegative, enlarge the constant to include these points. The result for each $\alpha_j$ is
$$
 (q-2-\varepsilon)h(\alpha_j)\le d(L_j)+N^{(1)}_{S}(D,\alpha_j)+C. \tag{1}
$$
Here $d(L)=\log|\operatorname{Disc}(L)|/[L:\mathbb Q]$ and the count is divided by $[L_j:\mathbb Q]$, as in the input. No $\alpha_j$ is a chosen mark.

## 2. A joint local estimate

For a finite place $v$ of $K$, let $v$ also denote the additive valuation normalized by $v(\varpi_v)=1$ and extended to $\overline{K_v}$. Set $\omega_v=\log\#\kappa(v)/[K:\mathbb Q]$. For distinct geometric roots viewed in $\overline{K_v}$ put
$$
 \delta_v(\alpha,\beta)=v(\alpha-\beta)-\min(0,v(\alpha))-\min(0,v(\beta)),
 \qquad P_v=2\sum_{\{\alpha,\beta\}}\delta_v(\alpha,\beta).
$$
All such distances are nonnegative by the ultrametric inequality. The unordered pairs are of distinct roots; use $\min(0,v(0))=0$. Define
$$
D_v=\sum_j\sum_{w\mid v} f_{w/v}\operatorname{ord}_{w}(\mathfrak D_{L_{j,w}/K_v}),\quad
T_v=\sum_{i,j}\sum_{w\mid v} f_{w/v}\mathbf1_{v(\alpha_{j,w}-b_i)>0}\quad(v\notin S).
$$
In $T_v$, $\alpha_{j,w}$ is the root in the indicated completion. The tower formula for discriminants and the norm formula for local ideals give
$$
\sum_j r_j d(L_j)=d\,d(K)+\sum_v\omega_v D_v,
\qquad
\sum_j r_j N^{(1)}_{S}(D,\alpha_j)=\sum_{v\notin S}\omega_v T_v. \tag{2}
$$
The latter uses distinct residues to count each place at most once. The claim is
$$
 D_v\le P_v,\qquad D_v+T_v\le P_v+\frac1\mu\sum_{i=1}^{q}v(F(b_i))\quad(v\notin S). \tag{3}
$$

**Within-block pairs pay the field discriminant.** Partition the embeddings which give the roots first by $G_j$ and completion $L_{j,w}/K_v$, and then by their restriction to the maximal unramified subfield $U$ of this completion. If the local residue degree is $f$ and ramification index is $e$, this gives $f$ disjoint blocks, each of $e$ roots. For one block conjugate the chosen copy of $U$ into $\overline{K_v}$. Its $\alpha$ generates the corresponding degree-$e$, totally ramified field over $U$. Write $g(T)=\sum_{\ell=0}^e a_\ell T^\ell$ for a primitive integral scalar multiple of its monic minimal polynomial over $U$. The elements
$$
1,\qquad \zeta_t=a_e\alpha^t+a_{e-1}\alpha^{t-1}+\cdots+a_{e-t+1}\alpha,\quad 1\le t<e,
$$
are integral over $\mathcal O_U$. If $v(\alpha)\ge0$ this is immediate. Otherwise divide $g(\alpha)=0$ by $\alpha^{e-t}$ to express $\zeta_t$ as minus a polynomial in $\alpha^{-1}$ with integral coefficients. The triangular change of basis from the power basis has determinant $a_e^{e-1}$. Thus the trace discriminant of this full integral lattice is $a_e^{2e-2}$ times the monic polynomial discriminant. Its valuation is at least the valuation of the relative field discriminant, since the lattice sits in the full ring of integers. The multiplicativity of the nonarchimedean Gauss norm gives $v(a_e)=-\sum_{\alpha\text{ in block}}\min(0,v(\alpha))$; here $U/K_v$ is unramified, so the valuation on $U$ has the same normalization. Consequently the lattice discriminant valuation equals $2\sum_{\text{within this block}}\delta_v(\alpha,\beta)$. Transitivity of the different and total ramification over $U$ identify the relative field discriminant valuation over $U$ with $\operatorname{ord}_w(\mathfrak D_{L_{j,w}/K_v})$. Summing the $f$ blocks pays the required factor $f$ in $D_v$. No tame-ramification assumption is made.

**Between-block pairs pay all but the first contact at each mark.** Fix $v\notin S$ and $b_i$. All roots in a block have the same valuation of $\alpha-b_i$, since all come from the same completion and $b_i\in K_v$. If they contact $b_i$, then this valuation is at least $1/e$. Suppose $g_i$ blocks contact $b_i$. Their contribution to $T_v$ is exactly $g_i$. If two blocks with sizes $e,e'$ both contact $b_i$, then their roots are integral, and each of their $ee'$ cross pairs has $\delta_v\ge1/\max(e,e')$. The total cross budget for the block pair is at least $2\min(e,e')\ge2$. Choose $g_i-1$ distinct block pairs forming a tree on the contacting blocks when $g_i\ge2$. Their unordered root pairs are disjoint from each other and from the pairs used for the discriminant. They are also disjoint from pairs used for another $b_{i'}$, because every block contacts at most one marked residue. Charge $g_i-1$ against this cross budget.

For the first contact, primitivity and the Gauss norm identity for the *original* $F$, now allowing poles of roots, give for integral $b_i$
$$
 v(F(b_i))=\sum_{\alpha\text{ distinct}}m(\alpha)\max(0,v(b_i-\alpha)).
$$
Indeed a pole root contributes $v(\alpha)$ to $v(F(b_i))-v(a)$, and $v(a)=-\sum_\alpha m(\alpha)\min(0,v(\alpha))$ cancels exactly these negative terms. This holds even at places dividing the leading coefficient. A contact gives $v(F(b_i))>0$; by the hypothesis and by $F(b_i)\ne0$, this discrete valuation is then $\ge\mu$. Charge the first contact to $v(F(b_i))/\mu$. With no contact there is nothing to charge and $v(F(b_i))\ge0$. This proves (3).

## 3. Global pair and evaluation budgets

Work in a splitting field of $F$ and use normalized weights at all its places. The local sum of all unordered pairs is invariant under permuting the geometric roots. Summing its absolute normalization over places of the splitting field above $v$ therefore gives exactly $\omega_v P_v$; the equality is the local degree formula, with $\operatorname{ord}_w=e(w/v)v$. For each fixed distinct pair $\alpha,\beta$, consider the local function
$$
-\log|\alpha-\beta|_w+\log^+|\alpha|_w+\log^+|\beta|_w
$$
with ordinary extending absolute values and absolute height weights. At finite places this is the normalized collision contribution. At archimedean places it is at least $-\log2$, by the triangle inequality. The global sum is $h(\alpha)+h(\beta)$ by the product formula applied to $\alpha-\beta$. Summing over pairs,
$$
 \sum_v\omega_v P_v\le 2(d-1)\mathcal H+d(d-1)\log2. \tag{4}
$$

For each nonzero evaluation, the product formula also gives
$$
 \sum_{v\notin S}\omega_v v(F(b_i))
 \le h([F])+n h(b_i)+\log(n+1), \tag{5}
$$
where $[F]$ is the projective coefficient vector. At the archimedean places use $|F(b_i)|\le(n+1)\max_\ell|a_\ell|\max(1,|b_i|)^n$; at a finite place in $S$ use $v(F(b_i))\ge n\min(0,v(b_i))$, since the coefficients are integral. Since the coefficients generate the unit ideal, every finite local coefficient maximum is 1, so the sum of the archimedean coefficient maxima logarithms is exactly $h([F])$. The projective coefficient height bound
$$
 h([F])\le\sum_j m_j r_j h(\alpha_j)+n\log 2
       \le m_*\mathcal H+n\log2 \tag{6}
$$
follows by Gauss multiplicativity at nonarchimedean places and the bound on each elementary symmetric function by $2^n\prod_\alpha\max(1,|\alpha|)^{m(\alpha)}$ at archimedean places, applied to the monic scalar multiple of $F$.

## 4. Coefficient, finite list, and consecutive bound

Multiply (1) by $r_j$ and sum. Substituting (2)–(6) yields
$$
 \big[(1-m_*/\mu)(M-d)-2d-\varepsilon\big]\mathcal H\le C', \tag{7}
$$
where $C'$ is computable from $K,n,\mu$ and the marks only. In particular it may include $d\,d(K)+dC+d(d-1)\log2$ and $\mu^{-1}\sum_i(n h(b_i)+n\log2+\log(n+1))$. Take the maximum over the finitely many choices of $d$ and retained mark subsets. The bracket is at least $1/(2\mu)$: write $d_0=n-\mu+2$. For $d\le d_0$ one has $d+2\mu d/(\mu-m_*)\le(2\mu+1)d_0$. For $d\ge d_0$, replace $m_*$ by $n-d+1$; the resulting function $d+2\mu d/(d-d_0+1)$ is convex in $d$ and its endpoint maximum on $[d_0,n]$ is attained at $d_0$. The difference of its values at $d_0$ and $n$ is $(\mu-2)(2\mu n/(\mu-1)-(2\mu+1))\ge0$. Thus $M$ exceeds the required bound by at least $1$; multiply this gap by $1-m_*/\mu\ge1/\mu$ and subtract $\varepsilon=1/(2\mu)$. This bounds $\mathcal H$ effectively.

Enumerate a finite superset of the possible algebraic roots using the bound on the coefficients of their primitive minimal polynomials from their height and their degree over $\mathbb Q$ (at most $n[K:\mathbb Q]$). This follows from the Mahler-measure formula and the elementary symmetric coefficient bound. Exact polynomial factorization and arithmetic over number fields determine which root multisets are $K$-rational and their multiplicities. For a monic polynomial in $K[T]$ so obtained, an integral primitive representative exists exactly when its coefficient fractional ideal is principal: the scalar must generate the inverse of that ideal. Principality and a generator are computable by number-field ideal/class-group algorithms. The representative is unique up to $\mathcal O_K^\times$, and the required valuations of its finitely many marked values can be checked exactly. This gives the finite list, not merely an unspecified finite set.

Let $H_0$ be the effective root-height bound for marks $1,\ldots,M$ and choose an integer $R$ with $\log R>2H_0+\log2$, e.g. $R=3^{2\lceil H_0\rceil+2}$. Integral translation preserves both primitivity (use the forward and inverse binomial changes) and all factor multiplicities. If a block of length $M+R$ existed without a factor of multiplicity $\ge\mu$, translate its beginning to $1$, and apply the height bound to $F(T)$ and $F(T+R)$. Any root $\alpha$ would then satisfy
$$
 \log R=h(R)\le h(\alpha)+h(\alpha-R)+\log2\le2H_0+\log2,
$$
a contradiction. Thus one can take $B(K,n,\mu)=M+R$. When $\mu=n$ the only possible factorization in the conclusion is a scalar times a single $K$-linear factor to the $n$th power. Over $\mathbb Q$, writing the root as $-v/u$ in lowest terms gives the primitive integer coefficient vector of $(uT+v)^n$ by Gauss's lemma. Two proportional primitive integer coefficient vectors differ by $\pm1$. Neither scalar $n$th-powers over general $K$ nor an optimal numerical consecutive threshold are asserted.

## Related Work

- Hector Pasten, [*Powerful values of polynomials and a conjecture of Vojta*](https://doi.org/10.1016/j.jnt.2013.03.001), *J. Number Theory* 133 (2013), 2964–2998. His conditional Theorem 2.1 and Corollary 2.2 concern monic polynomials in $K[T]$. Theorem 2.1 uses $2n^2+9n+1$ marks for $\mu=n$ and $2\mu n^2+(2\mu+1)n+1$ otherwise. The marked-line strategy and consecutive-value translation are due to Pasten.
- Sajad Salami, [*On powerful values of polynomials over number fields*, Theorem 1.1, arXiv:1707.05349v5](https://arxiv.org/html/1707.05349v5), *Albanian J. Math.* 17 (2023), [doi:10.51286/albjm/1701717650](https://doi.org/10.51286/albjm/1701717650). His final theorem is conditional, monic, and requires the marked values to be nonzero. It uses $2n^2+6n+1$ marks for $\mu=n$ and $2\mu n^2+\mu n+1$ otherwise, and addresses the size of the exception set. Our thresholds concern primitive integral polynomials, not all monic polynomials over $K$ with unrestricted denominators.
- Jack Ryan, [*Sharp Low-Genus Geometry at Seven Inputs, Effective Büchi Problems, and Diagonal Equations over Subrings of Number Fields*, Hexagon 2612.01741v1, Theorem 3.1 and Lemma 3.2, pp. 9–10](https://hexagonmath.org/pdf/2612.01741v1#page=9), December 2026. His fixed-test theorem concerns projective binary forms whose nonzero evaluation ratios are actual powers. His local estimate also controls ramification and truncated contacts jointly through projective root collisions and makes essential use of valuation divisibility of a power ratio. Powerful inputs do not imply that divisibility: both $8$ and $9$ are squareful, but $8/9$ is not a square. The argument here uses primitivity for the first contact and separates the full different and repeated contacts by unramified embedding blocks. It does not determine a least Büchi length.
- OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L270), December 11, 2026. The cited bounded-degree effective inequality gives the computed exceptional set and height constant used in (1). There is no Lean formalization of the present argument in this note.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument, checked the literature, and drafted the note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the local and global estimates and effectivity.
