# The absolute Jung constant of Baillon's space is two

## Exact historical question and scope

Elisabetta Maluta and Pier Luigi Papini, *Diametrically complete sets and normal structure*, J. Math. Anal. Appl. 424(2) (2015), 1335–1347, DOI https://doi.org/10.1016/j.jmaa.2014.12.004. Received August 11, 2014, available online December 5, 2014. Earlier Politecnico di Milano report QDD188 dated November 11, 2014 (department archive https://www.mate.polimi.it/collezioni-digitali-di-dipartimento/page/6/?cdd1=Submit&lg=en&stringa1=), printed p. 12 end of §4, primary PDF https://www.mate.polimi.it/biblioteca/add/quaderni/qdd188.pdf#page=13 (cover page accounts for +1); alternate primary https://www.mate.polimi.it/wp-content/themes/mymate/send_new.php?file=qdd188&tipo=1#page=13. The final accepted manuscript https://re.public.polimi.it/retrieve/e0c31c0e-bbae-4599-e053-1705fe0aef77/Diametrically%20complete%20sets%20and%20normal%20structure_11311-882762_Maluta.pdf#page=12 also contains the exact question, last paragraph of §4.

They discuss the space X = (⊕_{n≥1} ℓ∞^n)_2, a reflexive nonsuperreflexive space with normal structure but without uniform normal structure. They correct Amir's earlier J(X)=1 to the lower bound sqrt(2), then ask if J(X)<2, suggesting sqrt(2) as its value. This is a separate, explicit numerical question, not the general Question 4.1 (nonuniform property (G) versus normal structure).

Their normalization is J(X)=sup_{A:diam A=1} 2 r_X(A), where r_X(A)=inf_{c∈X}sup_{a∈A}||a−c||. The quantity is absolute, allowing centers anywhere in X. Their self-Jung constant J_s restricts centers to the closed convex hull. Our claim is J(X)=2, the maximal possible value. It is not a negative answer to the broader Question 4.1; Baillon's normal structure remains true.

## Later mistaken assertion

Jesús M. F. Castillo and Pier Luigi Papini, *The finite Jung constant in Banach spaces*, Banach J. Math. Anal. 18 (2024), article 32, DOI https://doi.org/10.1007/s43037-024-00341-1. Last bullet of their concluding questions explicitly states J(ℓ₂(ℓ∞^n))=√2 and J(ℓ₂(ℓ₁^n))=2, citing Amir's examples while correcting his erroneous value 1 for the former. The exact equality sqrt(2) is false, as shown below. This corrects their specific example, not their general renorming question. They use J_s for separable Jung in that newer paper (different from self-Jung notation in the 2014 source); our J and J_f do not suffer from this ambiguity. Full primary publisher text https://link.springer.com/article/10.1007/s43037-024-00341-1 ; full author mirror https://www.researchgate.net/publication/379844316_The_finite_Jung_constant_in_Banach_spaces .

Dan Amir, *On Jung's constant and related constants in normed linear spaces*, Pacific J. Math. 118(1) (1985), 1–15, DOI https://doi.org/10.2140/pjm.1985.118.1, p. 14 Examples 2.15(b,c), primary https://msp.org/pjm/1985/118-1/pjm-v118-n1-p01-s.pdf#page=15 , is historical predecessor: asserts 1 for ℓ₂(ℓ∞^n), and 2 for dual ℓ₂(ℓ₁^n). The first assertion was already known incorrect to Maluta–Papini 2014. No claim to be first in correcting 1 alone.

## Theorem and complete proof

The same result holds for every fixed real 1≤p<∞:
\[
 X_p=\left(\bigoplus_{n\ge1}\ell_\infty^n\right)_p,\qquad J(X_p)=J_f(X_p)=2.
\]
Here J_f denotes supremum restricted to finite sets. Thus the original p=2 case follows. If one instead uses compact convex sets the same construction applies to the convex hulls.

The upper bound 2 holds universally: any member of a nonempty bounded set is a center at radius equal to its diameter or less.

Fix integer m≥2; d=2m−1. Use 2m labels I={∞}∪Z/dZ. For each b∈Z/dZ form the perfect matching M_b consisting of pair {∞,b} and pairs {b−j,b+j}, 1≤j≤m−1 (mod d). Each matching partitions I into m pairs because the residues b, b±1,...,b±(m−1) are all distinct. Any pair {u,v} of distinct finite labels occurs in precisely the matching indexed by (u+v)/2 mod d, well-defined since d is odd. Pair {∞,v} occurs exactly at b=v. This proves that the d matchings partition all unordered pairs.

Choose d different blocks of X_p having dimensions at least m, for example block indexed n=m+b for representatives b=0,...,d−1. In block b assign the pair {∞,b} the first coordinate direction, and the pair {b−j,b+j} the (j+1)th direction. Give the two labels in each pair opposite unit vectors +e_k, −e_k, with either orientation. Thus for each label i∈I we obtain a vector x_i supported in these d blocks; its block b coordinate is one of ±e_1,...,±e_m, with every signed coordinate vector appearing exactly once as i ranges over I. Let A_m={x_i:i∈I}. Every x_i has norm d^{1/p}.

For any distinct i,j, their matching edge occurs in exactly one block; there their distance in sup norm is 2. In all remaining blocks they belong to different coordinate directions, so their sup distance is 1. Consequently their distance in X_p, independent of the pair, equals
\[
  \operatorname{diam}(A_m)=(d+2^p-1)^{1/p}.
\]

The origin covers A_m with radius d^{1/p}. To prove this is minimal even allowing arbitrary centers c∈X_p, consider an active block b of c and a matched pair assigned direction k. In that block the two distances satisfy
\[
 \|e_k-c_b\|_\infty^p+\|-e_k-c_b\|_\infty^p
 \ \ge\ |1-c_{b,k}|^p+|-1-c_{b,k}|^p\ \ge\ 2.
\]
The last inequality follows from convexity of |·|^p, since the two scalar absolute-value arguments can be written as 1−c_{b,k} and 1+c_{b,k}. Sum over all m pairs and divide by 2m: the averaged pth power of distance in block b is at least one. Summing over the d active blocks (all inactive block contributions are nonnegative) yields
\[
 \max_{i\in I}\|x_i-c\|_{X_p}^p
 \ \ge\ \frac1{2m}\sum_{i\in I}\|x_i-c\|_{X_p}^p\ \ge\ d.
\]
Hence r_{X_p}(A_m)=d^{1/p} exactly, and
\[
 J_f(X_p)\ge \frac{2d^{1/p}}{(d+2^p-1)^{1/p}}\longrightarrow 2
 \quad (m\to\infty).
\]
Together with J_f≤J≤2, this proves the theorem.

For the original p=2, finite witnesses have 2m points, diameter sqrt(d+3), and absolute radius sqrt(d). Already m=3, d=5 yields ratio sqrt(5/2)>sqrt(2). The centroid is zero because every block's signed basis vectors balance, so the same radius holds if restricted to the convex hull; its convex hull has the same diameter and radius (distance norm convex). The self-Jung constant 2 was already known for Baillon's p=2 space and is not new.

Optional companion, not counted: 2024 correctly assigns J=2 to the dual ℓ₂(ℓ₁^n). Elementary finite proof uses n=2^k−1 and all 2^k rows of the Walsh–Hadamard matrix of order 2^k, deleting its constant column. Place these vectors in one ℓ₁^n block. Distinct rows disagree at 2^{k−1} positions, hence distance 2^k=n+1; each coordinate is balanced ±1. The average ℓ₁ distance to any center is ≥n by scalar triangle inequality, achieved by zero. Ratio 2n/(n+1)→2. Thus both members of the 2024 pair have the same Jung constant 2, and that particular inequality example must be replaced. No assertion concerning whether some other reflexive space has unequal dual Jung constants, nor any general dual-equality renorming theorem.


## AI Usage
OpenAI Dot developed the construction and prepared the proof. An independent OpenAI Dot review checked the block decomposition, ambient radius bound and original and later statements. No human peer review or Lean verification is claimed.
