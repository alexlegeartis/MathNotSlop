# A reflexive space with property (G) and without normal structure

## Original questions and modern context

Elisabetta Maluta and Pier Luigi Papini, *Diametrically complete sets and normal structure*, J. Math. Anal. Appl. 424(2) (2015), 1335–1347, DOI https://doi.org/10.1016/j.jmaa.2014.12.004. Received August 11, 2014, online December 5, 2014. Earlier Politecnico di Milano report QDD188 dated November 11, 2014: https://www.mate.polimi.it/biblioteca/add/quaderni/qdd188.pdf ; printed pp. 7–8 (Questions 3.2–3.3 and Theorem 3.4), p. 12 (Question 4.1 and uniform analogue). Cover adds one to PDF page number. Alternate author primary p. 12 https://www.mate.polimi.it/wp-content/themes/mymate/send_new.php?file=qdd188&tipo=1#page=13 ; journal accepted manuscript primary https://re.public.polimi.it/retrieve/e0c31c0e-bbae-4599-e053-1705fe0aef77/Diametrically%20complete%20sets%20and%20normal%20structure_11311-882762_Maluta.pdf#page=8 and #page=12.

The linked exact questions are:
- Main Q3.2: whether, in a reflexive Banach space, every maximal diametral set is diametrically complete.
- Q3.3: whether a reflexive space admitting a diametral set must also admit one that is diametrically complete.
- Q4.1 (verbatim): “In reflexive spaces, does property (G) imply normal structure?”

The authors' Theorem 3.4 establishes that the statement of Q3.2 implies Q3.3, which is equivalent to Q4.1. Thus one counterexample to Q4.1 settles all three negatively. They prove the statements under the additional non-strict Opial property (Theorem 3.5 and Corollary 3.6), which our new example explicitly fails. The nonreflexive counterexample ℓ∞ is classical and already given in the original source. They also report a supposed counterexample for the corresponding uniform properties, but explain that the asserted J=1 of Baillon's ℓ₂-sum of ℓ∞^n is incorrect. The separate companion freeze determines that particular space's absolute Jung constant as 2, whereas the present theorem constructs a *different*, Hilbert-equivalent norm with J<2 and without normal structure.

Chan He, Horst Martini and Senlin Wu, *Complete sets in normed linear spaces*, Banach J. Math. Anal. 17 (2023), article 45, DOI https://doi.org/10.1007/s43037-023-00266-1, full primary https://link.springer.com/article/10.1007/s43037-023-00266-1, Propositions 67–69, pp. 39–40, restates the exact equivalences and the positive theorem only in the non-strict Opial subclass. This does not close the general question. Maluta–Yost's thin constant-width sets and the 2022/23 Kaczor et al. renormings with complete sets of empty interior are different, indeed lack property (G). D. Amir (1985), Examples 2.15(b,c), DOI https://doi.org/10.2140/pjm.1985.118.1, incorrectly assigned J=1 to Baillon's space; Castillo–Papini 2024 DOI10.1007/s43037-024-00341-1 concluding questions instead assign sqrt(2), which is incorrect by the adjacent separate proof. Neither gives the present counterexample. Older radius-ratio framework Amir–Franchetti 1984 DOI10.2307/1999588 distinct (relative/absolute radii and projection constants); no exact theorem found there.

Definitions: for nonsingleton bounded A, δ(A)=diam A, r_X(A)=inf_{c∈X}sup_{a∈A}||a−c||. Property (G) requires r_X(A)<δ(A) for every nontrivial bounded set (source often uses closed convex sets, equivalent by taking closed convex hull). Normal structure requires the same inequality with center restricted to closed convex hull, or equivalently that no nontrivial closed bounded convex set C is diametral (every point c∈C has sup distance δ(C)). Absolute Jung J(X)=sup_{δ(A)=1}2 r_X(A); self-Jung J_self restricts center to closed convex hull. Every diametrically complete set C has r_X(C)=r_C(C) by the known Moreno–Papini–Phelps theorem already used in source. Our main claim: there is a real Banach space linearly isomorphic to ℓ₂ with J(X)<2 but J_self(X)=2 and an explicitly exhibited diametral convex set. In particular it has (G) and lacks normal structure, and all linked questions receive a negative answer. No specific numerical value of J(X) is claimed here.

## 1. The norm and the diametral set

The argument is presented in a form useful for the uniform conclusion. Let H be a real Hilbert space and (e_i)_{i∈I} any infinite orthonormal family, possibly not spanning H. Fix positive weights w_j=2^{1−j}, j≥1. For x∈H set
\[
  W_I(x)=\sup\left\{ \sum_{j=1}^k w_j \langle x,e_{i_j}\rangle:
           k\ge0,\ i_1,\ldots,i_k\text{ distinct in }I\right\},
\]
where the empty sum is zero. Since ∑w_j=2 and ∑w_j²=4/3, W is nonnegative, finite, sublinear, positively homogeneous, and Lipschitz, with W(x)≤(2/√3)||x||_H by Bessel and Cauchy–Schwarz. On H⊕R define
\[
 N(x,t)=\max\!\left\{ \tfrac12\|x\|_H,\ |t|,\ W_I(x)-t,\ W_I(-x)+t\right\}. \tag{1}
\]
It is a norm: each entry is sublinear, the maximum is sublinear, symmetry follows by exchanging the last two entries under (x,t)↦−(x,t) and keeping the first two, and positivity/definiteness follow from the first two. Also
\[
 \max(\tfrac12\|x\|_H,|t|)\le N(x,t)\le (2/\sqrt3)\|x\|_H+|t| + \tfrac12\|x\|_H .
\]
Thus N is equivalent to the product Hilbert norm; the space is complete and reflexive.

Take H=ℓ₂(N), I=N, standard basis, and write X for this norm. For distinct i,j, N(e_i−e_j,0)=1, since W(e_i−e_j)=W(e_j−e_i)=1 (one positive coordinate of size one, no advantage from adding negative coordinates), and the half Hilbert norm is 1/√2. Similarly N(e_i,0)=1. Let
\[
 C=\overline{\operatorname{conv}}\{(e_i,0):i\ge1\}.
\]
It has diameter one, lies in the zero-t hyperplane and contains 0 (averages of first n vectors converge to zero). For any (x,0)∈C, x∈ℓ₂ and x≥0 coordinatewise. We have
\[
 N(e_i-x,0)\ge W(e_i-x)\ge 1-x_i\longrightarrow1.
\]
Every such distance is at most one by the diameter. Hence every point of C has farthest distance one and C is diametral. Thus X lacks normal structure and J_self(X)=2. The known positive theorem under non-strict Opial is not affected: (e_i,0) converges weakly to 0 with N(e_i,0)=1, while its distance to the external point (0,−1/2) is exactly 1/2 by (1).

## 2. Strict absolute radius for all separable bounded sets

We prove this for the general H,I and N in (1). Let A be a nontrivial norm-separable bounded subset of H⊕R, diameter D>0. Select a countable dense sequence (a_\nu) in A, repeating points for finite sets if necessary, with \(\lambda_\nu>0,\sum_\nu\lambda_\nu=1\). Its norm-convergent barycenter c=∑λν aν belongs to closed convex hull of A, and N(a−c)≤D for all a∈A. Write a=(x_a,t_a).

At c, the Hilbert and t terms of the radius in (1) are strictly less than D, uniformly on A. Indeed the Hilbert variance identity gives
\[
 \tfrac14\|x_a-x_c\|^2
  =\tfrac14\sum_\nu\lambda_\nu\|x_a-x_{a_\nu}\|^2
     -\tfrac14\sum_\nu\lambda_\nu\|x_{a_\nu}-x_c\|^2
  \le D^2-V,
\]
where V is the last nonnegative term. If V>0 this yields uniform strictness; if V=0, all dense sequence x-coordinates coincide, hence all of A's x-coordinates equal x_c and the term vanishes. Exactly the same argument for the scalar t (with factor one) works, whether its variance is positive or zero.

Define the remaining directional radii
\[
 R_+(c)=\sup_{a\in A}\{W_I(x_a-x_c)-(t_a-t_c)\},\qquad
 R_-(c)=\sup_{a\in A}\{W_I(x_c-x_a)+(t_a-t_c)\}.
\]
Both ≤D. If both <D, c is enough. If only R_+=D, replacing t_c by t_c−s (s>0 small) reduces R_+ by s, raises R_- by s, and changes the strict scalar term by at most s, while retaining the Hilbert term. The symmetrical shift works if only R_-=D. It therefore remains to exclude simultaneous saturation.

**Averaging observation.** Each finite ordered coordinate functional F(x)=∑_{j=1}^k w_j⟨x,e_{i_j}⟩ gives linear functionals f_+(x,t)=F(x)−t and f_−(x,t)=−F(x)+t on (H⊕R,N), with dual norm at most one. This follows from f_±(z)≤N(z) and symmetry. Suppose f_n is any such sequence of either sign and a_n∈A satisfy f_n(a_n−c)→D. Then for each fixed b∈\overline{conv}A we have
\[
 f_n(a_n-b)\to D,\qquad f_n(b-c)\to0. \tag{2}
\]
For b=aν, use D−f_n(a_n−c)=∑λν(D−f_n(a_n−aν)), whose terms are nonnegative since a_n,aν∈A and ||f_n||≤1. Every fixed summand then tends to zero. Extend to finite convex combinations, then the closed convex hull by the uniform dual-norm bound, and subtract to get the second assertion.

Assume R_+(c)=R_-(c)=D. For the negative sign choose b_j∈A and finite-coordinate g_j=−G_j+t with g_j(b_j−c)→D (supremum definition). As H⊕R carries an equivalent Hilbert norm, take a weakly convergent subsequence b_j⇀b∈\overline{conv}A (closed convex hull weakly closed); retain notation. By (2), g_j(b_j−b)→D. With u_j=x_{b_j}−x_b, t_{b_j}−t_b→0, hence
\[
 -G_j(u_j)\to D.
\]
All G_j use positive weights summing ≤2. For all sufficiently large j there is a coordinate k_j∈I with \(\langle u_j,e_{k_j}\rangle\le-\eta\), where η=D/4: otherwise −G_j(u_j)≤D/2. Because u_j⇀0, for every fixed coordinate i eventually |⟨u_j,e_i⟩|<η, so k_j escapes every finite subset of I. In particular for each fixed x∈H the coefficients ⟨x,e_{k_j}⟩ tend to zero by Bessel.

Choose integer R so that \(R(\eta/4)^2>4D^2\), for example R=1025. Let w_R>0. Fix small \(\epsilon>0\) with \(3\epsilon<w_R\eta/4\). By positive saturation and (2) choose a∈A and finite positive-sign functional f=F−t with f(a−b)>D−ε. If it has fewer than R coordinate ranks, extend its finite list to at least R distinct coordinates by choosing new coordinates on which |⟨x_a−x_b,e_i⟩| is arbitrarily small. This is possible because I is infinite and Bessel gives finitely many coordinates exceeding any fixed positive threshold. The change in f(a−b) from added ranks is bounded in absolute value by 2 times that threshold. Choose the threshold so small that the extended functional still satisfies f(a−b)>D−2ε; use the same notation f for it. In particular it remains a legal functional of dual norm ≤1.

Since b is in the closed convex hull of A, N(a−b)≤D, whence \(\|x_a-x_b\|≤2D\). By Bessel and the choice of R, among its first R coordinates i_r one has
\[
 |\langle x_a-x_b,e_{i_r}\rangle|<\eta/4.
\]
Now hold a and this whole finite functional f fixed, and choose j sufficiently large that:
* k_j is outside its finite coordinate support;
* |⟨u_j,e_{i_r}⟩|<η/4, by weak convergence;
* |⟨x_a−x_b,e_{k_j}⟩|<η/8, since k_j escapes finite subsets;
* f(a−b_j)>D−3ε, by weak convergence and f(a−b)>D−2ε.

Thus at the old coordinate i_r the coefficient of x_a−x_{b_j} is at most η/2, but at the fresh coordinate k_j it is at least 7η/8. Replace i_r by k_j at rank r in F, leaving other ranks and the t coefficient unchanged. The resulting f' is still a valid positive-sign coordinate functional, because k_j was not already used. Its value satisfies
\[
 f'(a-b_j)\ge f(a-b_j)+w_r(7\eta/8-\eta/2)
  >D-3\epsilon+\tfrac38 w_R\eta>D.
\]
This contradicts N(a−b_j)≤D. Both directional radii cannot saturate. The t-shift described above gives a center of strict radius smaller than D.

This proves property (G) for all separable nontrivial bounded subsets of the general space (1), and hence for all nontrivial bounded subsets of the original separable X. Notice the replacement argument handles arbitrary weak limit b, not just zero: (2) transports the near-saturation to b, and escaped coefficients of the single fixed difference x_a−x_b vanish by Bessel. No unproved passage through infinitely many changing functionals occurs.

## 3. Uniform strictness via a Hilbert ultrapower

We strengthen the conclusion to J(X)<2. The construction below includes complete details so no assumption of uniformity from mere strictness is used.

Choose a nonprincipal ultrafilter U on N. For bounded sequences in H=ℓ₂ let [x_k] denote equivalence classes modulo lim_U||x_k−y_k||=0. The inner product lim_U⟨x_k,y_k⟩ is well-defined and gives an inner product space; write H_U for its Hilbert completion (the usual Hilbert ultrapower, but the explicit completion avoids needing a completeness theorem). Define I_U=N^N modulo equality on a set belonging to U. For \(\iota=[i_k]\in I_U\), let E_\iota=[e_{i_k}]. These unit vectors are orthonormal: for different classes the indices differ U-almost everywhere, so their inner product is zero. This family is infinite. It need not span H_U.

For every bounded Hilbert sequence (x_k) we claim
\[
  W_{I_U}([x_k])=\lim_{\mathcal U} W_{\mathbb N}(x_k). \tag{3}
\]
For the lower bound on the right, take any finite distinct \(\iota_1,\ldots,\iota_q\) represented by integer sequences \(i_{r,k}\); on a U-large set their indices are pairwise distinct (finite intersection). The corresponding sum is therefore ≤W_N(x_k) there. Ultralimit gives the sum of coefficients in H_U by the inner product; take supremum over all finite lists.

For the other inequality define \(W^{(q)}\) with lists of length at most q. If \(\sup_k\|x_k\|≤M\), then
\[
 0\le W(x_k)-W^{(q)}(x_k)\le M\sum_{j>q} w_j= M\,2^{1-q}.
\]
For each k pick a list of length ≤q whose value is within 1/k of W^{(q)}(x_k). It can be padded to exactly q distinct indices with arbitrarily small additional loss, e.g. ≤1/k, by using unused coordinates of x_k tending to zero. Thus pick exactly q distinct indices i_{1,k},...,i_{q,k}. Their classes in I_U are distinct. Their ultralimit sum is ≤W_{I_U}([x_k]) and at least lim_U W^{(q)}(x_k). Let q→∞ and use uniform tail bound, proving (3).

A bounded sequence of points (x_k,t_k) of X corresponds to ([x_k],t) with t=lim_U t_k (finite). By (3) and finite max commuting with ultralimits,
\[
 \lim_{\mathcal U}N(x_k,t_k)
     =\max\{\tfrac12\|[x_k]\|,\ |t|,\ W_{I_U}([x_k])-t,\ W_{I_U}(-[x_k])+t\}.
\]
The right is precisely (1) on H_U⊕R with its nonstandard orthonormal family. The representative points are dense in this space (constant t representative for any t, and H_U was the completion). Call it Y. It is equivalent to a Hilbert space and reflexive, and the conclusion of §2 applies to every separable bounded subset of Y.

Suppose J_f(X)=2 (supremum over finite nontrivial sets). Choose finite A_k⊂X of diameter one and r_X(A_k)>1−1/k (for k≥2; arbitrary for k=1). Translate each by one of its members to have all elements norm ≤1. Consider the subset
\[
 A^*=\{([x_k],\lim_U t_k):(x_k,t_k)\in A_k\text{ for every }k\}\subset Y.
\]
It has diameter ≤1 by the distance identity above. For each representative center c∈Y coming from bounded (c_k) in X, choose a_k∈A_k maximizing N(a_k−c_k)≥r_X(A_k)>1−1/k. Its corresponding point of A* has distance at least one from c. The farthest-distance function of A* is 1-Lipschitz in c, so by density every center in Y has farthest distance at least one. As r≤diam for any nonempty set, r_Y(A*)=diam(A*)=1.

Now use weak compactness to extract a countable witness, since A* itself need not be norm-separable. For every integer j≥2 there exists a finite F_j⊂A* with r_Y(F_j)>1−1/j. Otherwise all finite sets including a fixed a0∈A* have some center within distance \(1-1/(2j)\) of all their members (use radius infimum and the strict margin). The weakly closed balls in Y of this common radius, centered at each member of A*, then have the finite intersection property inside the anchor weakly compact ball centered at a0. Reflexivity gives an element of their total intersection, contradicting r_Y(A*)=1. Thus B=∪_{j≥2}F_j is countable, diameter ≤1, with r_Y(B)≥sup_j r_Y(F_j)=1, hence is nontrivial and diam(B)=r_Y(B)=1. This contradicts §2 for separable subsets of Y.

Therefore J_f(X)<2. Finally the same finite intersection property in reflexive X gives J(X)=J_f(X): if a set of diameter one has absolute radius greater than J_f(X)/2, choose any intermediate radius and use the anchor compactness argument, since each finite subset has radius ≤J_f(X)/2 (and diameter ≤1). The resulting common center would be contradictory. Hence
\[
 \boxed{J(X)<2=J_{\rm self}(X).}
\]
The proof is nonquantitative for the strict upper bound. This suffices for the source's referenced uniform-property distinction as well as (G). We do not claim a best value of J(X).

## 4. Exact crosswalk to the original questions

Our C is diametral and X is reflexive. By §2, every nontrivial bounded subset has absolute radius strictly less than its diameter. By Maluta–Papini's Proposition 2.3(b) (equivalently the known absolute/self-radius equality for complete sets), every nontrivial diametrically complete set then has nonempty interior and cannot be diametral. Thus Q3.3 is false. A maximal diametral set exists containing C, by the source's Zorn argument: any totally ordered chain of diametral supersets of C of diameter 1 has a union of diameter 1 and every member point still has farthest distance 1, so closure/closed convex hull is diametral (or restrict the chain to closed convex members, then closure union is convex). It cannot be complete. This refutes Main Q3.2. Q4.1 is directly false. Treat the interlinked questions as one historical group; no inflated independent count. The new uniform example is a stronger result on the same norm, not a separate historical problem claim. The separate Baillon numerical question has a different proof and scope.


## AI Usage
OpenAI Dot developed the proof. Independent OpenAI Dot mathematical and source reviews checked the original formulations, replacement argument, and ultrapower and weak-compactness reductions. No human or Lean review is claimed.
