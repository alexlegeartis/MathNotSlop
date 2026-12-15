# Poonen’s Rational-Point Decision Question (2007): Two Extra Dimensions

Alexey Kravatskiy · 15 December 2026 · OpenSmallProblems

## Abstract

Fix a number field $k$ and $n\ge 0$. A decision procedure for $k$-points on smooth projective geometrically integral $(n+2)$-folds suffices to decide $k$-point existence on arbitrary $k$-varieties of dimension at most $n$, and to list their $k$-points whenever the set is finite. This answers the question in Poonen’s *Existence of rational points on smooth projective varieties* (2009), §12(i). The new step replaces the product of one Châtelet-surface family for each ambient affine coordinate by a single such family. A norm form separates affine and boundary points over $k$ without a rational base point.

## 1. The arithmetic input

Let $\infty=(1:0)$. Poonen, [J. Eur. Math. Soc. 11 (2009), 529–543](https://ems.press/journals/jems/articles/1924), Proposition 7.2, provides a projective family of Châtelet surfaces $\mu:W\to\mathbf P^1_k$, smooth above all $t\in\mathbf P^1(k)$, with $\mu(W(k))=\mathbf P^1(k)\setminus\{\infty\}$. The relative dimension where it is smooth is two. For fixed $k$ one can fix one finite description of such a family independently of all inputs. If the construction is also to be effective in $k$, use the finite list $\mu_c:W_c\to\mathbf P^1$ supplied by his §9. Each is smooth above every $k$-rational parameter and $\mu_c(W_c(k))$ omits $\infty$, and at least one member has exactly the full complement as its image. The last claim is the choice of a good $c$ among the finitely many candidates in §9, not an algorithm requiring identification of that candidate. The bad candidates can only discard some affine $k$-points. Both methods below work with this finite list.

In the [author’s arXiv v1](https://arxiv.org/pdf/0712.1782), the corresponding references are Proposition 6.2, §8, and question §11(i); in the [journal PDF](https://ems.press/content/serial-article-files/31670?nt=1#page=14), use Proposition 7.2, §9 and §12(i). Poonen's product construction is Lemma 8.1 in the journal.

## 2. A single parameter for affine and boundary points

**Lemma 1.** For a closed reduced subscheme $U\subset\mathbf A^N_k$ and its reduced projective closure $X\subset\mathbf P^N_k$, there are a projective $k$-variety $G$, a projective morphism $\nu:G\to X$ and a morphism $f:G\to\mathbf P^1_k$ with the following properties:

1. $\nu$ is an isomorphism over $U$ and on a neighbourhood of every point of $X(k)$.
2. For $q\in G(k)$, $f(q)\ne\infty$ if and only if $\nu(q)\in U(k)$.
3. $G,\nu,f$ are computable from the given data.

**Proof.** Let $L/k$ be an extension of degree $N+1$, with basis $b_0,\ldots,b_N$. Such an extension can be computed, for example from an Eisenstein polynomial $T^{N+1}-\varpi$ with $v_{\mathfrak p}(\varpi)=1$ at a chosen finite prime. The homogeneous polynomial
$$
F(X_0,\ldots,X_N)=\operatorname N_{L/k}\!\left(\sum_{i=0}^Nb_iX_i\right)
$$
has degree $N+1$ and has no zero at a $k$-point of $\mathbf P^N$. Indeed, a nonzero $k$-vector gives a nonzero element of the field $L$, and a nonzero element has nonzero norm. The norm is computed as the determinant of the multiplication matrix.

Take $G$ to be the reduced closure of the graph of
$$
X\dashrightarrow\mathbf P^1,\qquad x\longmapsto [F(x):X_0(x)^{N+1}]
$$
on the open subset where the two homogeneous forms are not both zero. Over that open subset the graph is already closed in the product, so projection to $X$ is an isomorphism there. This open contains $U$ and all $X(k)$; over each rational point the value is $\infty$ exactly when $X_0=0$, which is exactly the complement of $U$ in $X$. The coordinate projections and a saturated graph ideal are computable. $\square$

## 3. Smooth projective models of bounded dimension

**Lemma 2.** Given a smooth affine $U/k$ of dimension $m$, one can produce finitely many smooth projective $k$-varieties of dimension at most $m+2$ and morphisms from them to $X$, the projective closure of $U$, such that their images on $k$-points have union $U(k)$.

**Proof.** For each allowed $c$, form the projective fiber product $Z_c = G\times_{f,\mathbf P^1,\mu_c}W_c$. A $k$-point of $Z_c$ projects to a $k$-point of $X$, and its image in $\mathbf P^1(k)$ is not $\infty$. By Lemma 1, it therefore lies over $U(k)$. If $c$ is good, every $u\in U(k)$ has a $k$-point in this fiber product because $f(\nu^{-1}u)$ is finite. In the one-family version, every $u$ lifts to that family.

Over $U$, identify $G|_U$ with $U$. Let $Q_c$ be the open locus in $Z_c|_U$ where $Z_c|_U\to U$ is smooth of relative dimension two. The smoothness of $\mu_c$ above every rational parameter shows that $Q_c$ contains every $k$-point of $Z_c$. It is itself smooth over $k$ since $U$ is smooth. Its dimension is at most $m+2$, by the relative dimension formula. Take its reduced closure $\overline{Q_c}$ in $Z_c$, discarding it if empty. This is still projective and of dimension at most $m+2$; $Q_c$ is an open subscheme of that closure, with unchanged reduced structure. This step removes any need to control dimensions of bad geometric components of $Z_c$.

In characteristic zero use a projective resolution of $\overline{Q_c}$ that is the identity over its smooth locus, in particular over $Q_c$. Every $k$-point in $Q_c$ lifts. A $k$-point of the resolution still maps to a $k$-point of $Z_c$, so resolution cannot introduce a false positive at the boundary or at a forbidden parameter. Take connected components afterward. All operations are effective: form fiber products and compute the open smooth locus, then take its reduced closure and use effective characteristic-zero resolution as in [Encinas–Hauser, 2002](https://doi.org/10.1007/PL00012443). $\square$

## 4. The decision and enumeration result

**Theorem.** Fix $n\ge0$ and a number field $k$. If there is an algorithm deciding $Y(k)\ne\varnothing$ for smooth projective geometrically integral varieties $Y/k$ of dimension exactly $n+2$, then there are algorithms (i) deciding $V(k)\ne\varnothing$ for arbitrary $k$-varieties $V$ of dimension at most $n$, and (ii) computing the entire set $V(k)$ under the promise that it is finite.

**Proof.** First pass to the reduction $V_{\rm red}$, which does not change $k$-points. Use finite affine patches and successively stratify by the smooth locus and its smaller-dimensional closed complement. Cover the smooth open loci by finitely many affine principal opens. This gives finitely many smooth affine locally closed pieces of dimension at most $n$ whose union is $V$. Their rational points may be tested separately. Apply Lemma 2 to each.

The smooth projective outputs are split into their $k$-connected components; connected components and geometric integrality are computable, as also used by Poonen in §10. A connected smooth $k$-variety with a $k$-point is geometrically integral (Poonen, Lemma 10.1), so discarding the other components does not delete any $k$-points. If a surviving component has dimension $d<n+2$, multiply by $\mathbf P^{n+2-d}_k$, which is smooth projective geometrically integral and has a $k$-point. The products all have the promised dimension and their point-existence answers have the same finite disjunction as $V$. The decision reduction is therefore a computable finite disjunction of oracle queries; §12(i) asks for an algorithm, not a single many-one instance.

For (ii), first apply (i). If the answer is positive, enumerate affine $k$-coordinate tuples until one checked point $P$ is found; repeat on $V\setminus\{P\}$. Schemes obtained by deleting finitely many points still have dimension at most $n$. If $V(k)$ is finite, the process stops exactly when the decision algorithm first returns no on the remainder. Thus it gives a list, not just an upper bound or a count. $\square$

## 5. Scope and prior checks

This statement and proof use the 2009 Châtelet-surface construction, standard computational algebraic geometry and characteristic-zero resolution. They do not require effective Vojta, the new exact Mordell count, or any claim about the decidability of Hilbert’s tenth problem over $\mathbf Q$. The exact old question is §12(i), p. 542, originally arXiv §11(i), posted 2007. The paper proves dimension addition two for curves, but uses a product in higher dimension. There is no claim here to answer §12(ii) or the smooth-hypersurface question §12(iii).


**AI acknowledgment.** OpenAI Dot assisted with finding the norm-form construction, checking the argument, and preparing this note.

