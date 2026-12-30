# A direct statistic-preserving bijection for dual lattice-path corridors (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

We give a direct bijection between the paths in a lattice-path corridor and its dual that preserves the marking statistic of Engström, Sanyal and Stump. At each step, the map applies a geometric involution that exchanges appropriate paths with opposite final letters, then recurses on a shorter corridor. The known standard-complex bijection is used only to prove correctness; the construction does not compute its intermediate index set. This answers their 2019 proof-method question.

## Original question and result

Engström, Sanyal and Stump ([2019 preprint, Open problem 1](https://arxiv.org/pdf/1911.12290v1#page=9)) ask for a statistic-preserving bijection between lattice paths in a corridor $\mathcal L[U,L]$ and its dual $\mathcal L[L^*,U^*]$, where the star exchanges east and north steps. The displayed equality in the problem uses $\operatorname{st}_{L^*}$ on the target path, but the next paragraph makes the intended $\operatorname{st}_{U^*}$ explicit, consistent with the target's lower boundary $U^*$.

The authors already establish the unique bijection identifying the common standard-complex label $J$. They explicitly ask for a direct construction:

> The open problem is thus to provide a bijection without referring to the set $J$ in the first place.

We construct the requested map using a local switch and recursion on a shorter corridor. The local adjacent-rank path transformation and the characterization of paired endings are due to Engström, Sanyal and Stump (Lemma 4.16 and Corollary 4.18). Their deletion-contraction recurrence and standard-complex duality are essential to the proof. The new contribution is the direct recursion, not the abstract existence of the statistic-preserving bijection.

**Theorem.**
For every lattice-path corridor $\mathcal C=\mathcal L[U,L]$, there is a direct geometrically specified bijection $\Phi_{\mathcal C}:\mathcal L[U,L]\longrightarrow\mathcal L[L^*,U^*]$ such that
$$
\operatorname{st}_{U^*}(\Phi_{\mathcal C}(C))=\operatorname{st}_{L}(C)
$$
for every path $C$ in $\mathcal C$. The construction does not compute the intermediate standard-complex label.


## 1. Notation and known results

A path of length $n$ and east rank $d$ is a word in the letters $e,n$ with $d$ east and $n-d$ north steps. To avoid confusion, denote the north letter by $v$ below; the integer length is still $n$. Let $E(C)$ be the east-step index set of a path $C$. If the two boundaries $U,L$ have the same endpoints and $U$ is weakly above $L$, the corridor consists of paths $C$ satisfying for each prefix length $k$
$$
 \#E(U_{\le k})\le\#E(C_{\le k})\le\#E(L_{\le k}).
$$
Write $U^b,L^b$ for the words obtained by deleting the *last occurrence* of letter $b\in\{e,v\}$ from each boundary whenever the corresponding branch exists. If $C=Pb$ is in the corridor, its prefix $P$ belongs to the minor corridor $\mathcal C_b=\mathcal L[U^b,L^b]$. This is the source's prefix decomposition at the beginning of Section 4.3. The branch $b=e$ is nonempty iff the last letter of $U$ is $e$, and the branch $b=v$ iff the last letter of $L$ is $v$. In the dual corridor the branch of last letter $b^*$ has prefixes exactly $\mathcal C_b^*=\mathcal L[(L^b)^*,(U^b)^*]$: interchanging letters commutes with removing their last occurrence.

The original authors define a demarcation path for $C$ relative to $L$ by pairing the two words' steps. At each index choose $v,e,\mathrm{diag},\varepsilon$ respectively when the pair of letters $(C_i,L_i)$ is $(v,v),(e,e),(v,e),(e,v)$. Thus its horizontal coordinate is that of $L$ and its vertical coordinate that of $C$. Draw the marking path from the initial point to the common endpoint, choosing a diagonal (unit northeast) step whenever possible without going above $C$ or below this demarcation path, and replacing it by a horizontal or vertical step when blocked from above or below, respectively. An east step of $C$ is marked when its geometric segment is also an east step of the marking path. The source's statistic $\operatorname{st}_L(C)$ is the set of unmarked east-step indices. For $C$ of smaller east rank than $L$ but the same word length, use the source's extended definition (immediately before Lemma 4.16): append the rank difference many east steps to $C$ and north steps to $L$ until their endpoints coincide, and restrict to the original indices for the statistic.

For proof only, let $\Lambda_\mathcal C(C)$ be the label of an $n$-step path under the original bijection from paths to lexicographic standard-complex faces. By Theorem 4.8 this label equals $\operatorname{st}_L(C)$. By Proposition 2.6 the sets of labels of a corridor and its dual are equal. By Corollary 1.2 and its proof, with $\mathcal S_b$ denoting the set of labels for $\mathcal C_b$ (empty if the branch does not exist),
$$
 \begin{split}
 \Lambda_\mathcal C(Pv)&=\Lambda_{\mathcal C_v}(P),\\
 \Lambda_\mathcal C(Pe)&=\Lambda_{\mathcal C_e}(P)\cup
 \begin{cases}
 \{n\} &\Lambda_{\mathcal C_e}(P)\in\mathcal S_v,\\
 \varnothing &\text{otherwise}.
 \end{cases}
 \end{split}
 \tag{1}
$$
Each prefix label map is injective. For $b$ fixed, denote its dual by the opposite letter $b^*$.

## 2. Pairing of opposite endings using one geometric flip

Call two paths $Pe,Qv$ paired if the minor labels of their prefixes agree. This language is part of the proof, not a computational instruction to find their labels. Each path has at most one partner, by injectivity of the minor label maps. Corollary 4.18 of the source identifies these paired east-ending paths with the paths whose full label contains the final index. We now compute the partner geometrically.

If either ending branch is empty, every path has no partner. Otherwise $U$ ends $e$ and $L$ ends $v$, and hence $0<d<n$. Put $B=L_{\le n-1}=L^v$, a path of length $n-1$ and east rank $d$. For any $e$-ending prefix $P$ (east rank $d-1$), $P$ is weakly above $B$ in the unequal-rank sense of the source. Its extended marking path relative to $B$ is exactly the marking path of $Pe$ relative to $Bv=L$; the labels on the original indices agree with the $e$-minor labels by Theorem 4.8 and Corollary 1.2. For any $v$-ending prefix $Q$, its rank is $d$, its lower boundary is $B$, and the corresponding prefix label is $\operatorname{st}_B(Q)$. In particular $\operatorname{st}_B(P)$ in the extended convention and $\operatorname{st}_B(Q)$ are the two minor labels.

The original Lemma 4.16 (published p.777; arXiv v1 p.13) supplies an invertible local operation on words of length $n-1$ above $B$: from a rank-$(d-1)$ path $P$, if its original endpoint is not on its extended marking path, replace the **last north step whose segment starts on the marking path** by an east step to obtain rank-$d$ path $Q$ above $B$ with the same label. The inverse, from rank $d$, replaces the **last marked east step** by a north step. The hypothesis of an equal label of size at most $d-1$ in the rank-$d$ family is equivalent to there being at least one marked east step, since the rank is $d$. Truncating whole paths to their first $n-1$ indices is essential here. Both $d=1$ and $d=n-1$ are covered by this lemma, whose lower-rank input may have rank zero.

This yields the following direct geometric partner rule.

* If the input ends $e$, compute its prefix marking path relative to $B$ by the extension described above. If the prefix endpoint lies on that marking path, leave the input unpaired. Otherwise use the last-north-starting-on-mark operation to obtain $Q$, and propose $Qv$ as partner. Accept exactly when it lies in the original corridor.
* If the input ends $v$, compute its prefix marking path relative to $B$. If it has no marked east step, leave the input unpaired. Otherwise change the last marked east step to a north step, obtaining prefix $P$, and propose $Pe$. Accept exactly when it lies in the original corridor.

These operations do not compute any unmarked-index set. The acceptance test is just the displayed prefix inequalities. Lemma 4.16 proves the two flips inverse on the appropriate unrestricted upper families, with label preservation. It also proves exhaustiveness: if an actual opposite-ending path had the same label, then it would be the lemma's unique image or preimage, with the stipulated noncontact or existence condition. Proposition 4.17 of the original paper also gives this uniqueness; in the equal-rank $d$ family uniqueness holds by Theorem 4.8 after selecting an unrestricted upper boundary. The rank-$(d-1)$ unequal-lower label is exactly the rank-$(d-1)$ label for the shortened lower boundary (apply Theorem 4.8 and Corollary 1.2 to $Pe$ with $L=Bv$, and remove its final index), so it too is globally injective on the above-lower family. Any rank-$(d-1)$ prefix above $B$ extends by $e$ to a path above $Bv$; no upper boundary is needed for this assertion. Thus rejecting the unique proposal outside the corridor cannot miss any other partner. This verifies the equivalence of the geometric rule to the proof-only notion of pairing.

In fact the acceptance test for the rank-increasing flip is automatic when the input $Pe$ belongs to the corridor: changing one $v$ to $e$ increases all subsequent prefix east counts, so it remains above the upper prefix bound in east-count notation, while the lemma ensures the lower bound $B$. Appending $v$ preserves the endpoint. The rank-decreasing reverse may fail the opposite bound, and retaining the acceptance test on both sides makes the rule symmetric and unambiguous.

Let $\sigma_\mathcal C$ exchange each geometric pair of whole paths in the corridor and fix all unpaired paths. This is an involution, defined entirely by local marking geometry.

## 3. The direct duality map

For every corridor $\mathcal C=\mathcal L[U,L]$, define $\Phi_\mathcal C$ recursively on its path length. For the empty corridor-length zero path set $\Phi(\varnothing)=\varnothing$. For $n>0$:

1. Apply the geometric switch from Section 2 to the input $C$, obtaining $\sigma_\mathcal C(C)=Pb$.
2. Recursively apply $\Phi_{\mathcal C_b}$ to the shortened path $P$ in its own minor corridor, producing $P'$ in the dual minor corridor.
3. Return $P'b^*$.

The construction uses no enumeration of paths and no intermediate standard-complex set or unmarked-index list. At each of $n$ recursions one finds the marking path and a single appropriate contact/marked segment if needed, computes a valid proposed partner, and performs a one-step deletion. Each recursive step uses only the incidence geometry of paths of length at most $2n$, so the total procedure requires polynomially many elementary grid operations.

## 4. Proof that the map preserves the statistic and is bijective

Induct on path length. The assertion is immediate for length zero. All output paths lie in the dual corridor because $\sigma_\mathcal C$ stays in the original corridor, the shorter recursion stays in $\mathcal C_b^*$, and adding $b^*$ is exactly the dual final-letter branch.

For any input write $C=Q a$. Denote its prefix minor label by $J_0=\Lambda_{\mathcal C_a}(Q)$. Using the pairing characterization and uniqueness, the switch preserves that prefix label: $\Lambda_{\mathcal C_b}(P)=J_0$ for $\sigma_\mathcal C(C)=Pb$, whether or not a switch occurs. By induction the shorter output $P'$ has the same label $J_0$ in $\mathcal C_b^*$. The label sets of each minor and its dual coincide by Proposition 2.6. Thus $J_0$ belongs to both original minor label sets precisely when it belongs to both dual minor label sets. In particular paired status is preserved as a property of the common prefix label.

Equation (1) shows that the original full label equals $J_0$ with an extra $n$ **exactly** if the input is paired and ends $e$. Similarly the output full label is $J_0$ with an extra $n$ exactly if the output prefix label is paired and the output ends $e$. If unpaired, neither full label contains $n$. If paired, the switch changes $a$ to $b=a^*$, so the output's final letter $b^*=a$; then both full labels contain $n$ or neither, according to $a$. This proves label equality in all cases. With Theorem 4.8 it yields
$$
 \operatorname{st}_{U^*}(\Phi_{\mathcal C}(C))=\operatorname{st}_L(C).
$$

Bijectivity can also be proved directly by induction independently of these label equalities. The switch is a permutation of the original path family. Then the shorter bijections separately map each last-letter branch onto its opposite dual branch; appending the swapped final letters gives disjoint images covering the target corridor. Thus their composition is a bijection. This works unchanged in rank zero, full rank, singleton corridors, and corridors with only one nonempty final-letter branch. The operation sends a corridor's lower boundary to the dual lower boundary and upper boundary to the dual upper boundary, as follows also from label uniqueness and the original source's statement.

The method answer is therefore genuinely direct: the function $\Phi_\mathcal C$ is specified by segment contacts, letter replacements, corridor tests and word recursion only. Standard-complex labels are invoked solely to verify it. This is not the previously observed composite $\Lambda_{\mathcal C^*}^{-1}\circ\Lambda_\mathcal C$, which would compute the entire intermediate set $J$ explicitly. Of course the proved maps agree as functions by uniqueness; novelty of that abstract existence, the label sets or the local geometric transformation is not claimed.

## Related work

The standard-complex construction of Engström, Sanyal and Stump ([2022](https://doi.org/10.1007/s10013-021-00546-z)) proves dual invariance, the deletion-contraction recurrence and the marking description. Their Lemma 4.16 gives the local flip used above, while Corollary 4.18 identifies the paired east-ending paths. The recursion here combines this local geometry with complementing the terminal letter. Bergeron, Mootoo and Vyas ([2022, Remark 3.1](https://doi.org/10.54550/eca2022v2s3r21)) connect the standard complex to a Catalan path ideal, posing a separate question about homogeneous components. Dorpalen-Barry and Stump ([2025, Remark 3.10](https://arxiv.org/abs/2204.05829v2)) use the standard-monomial recurrence for poset order rings. Neither construction is the direct lattice-path duality considered here.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the complete mathematical proof, and related literature.
