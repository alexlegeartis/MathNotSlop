# Finite presentations for higher-dimensional partial Brin–Higman–Thompson monoids (2020)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

The partial Brin–Higman–Thompson monoid is finitely presented in every dimension, for every alphabet of size at least two and every positive finite root count. Starting from a finite presentation of its total submonoid, we adjoin finitely many partial identities and relations. The finite orbit structure of clopen partitions and a local equality relation reduce arbitrary partial-function equalities to equalities of total functions. This settles the higher-dimensional cases of Birget's 2020 question; dimension one was established by Cirpons, Elliott, Levine and Mitchell.

## Original question and prior results

[Birget (2020), p. 21, following Theorem 5.2](https://arxiv.org/pdf/2006.15355v1#page=21). Birget asked about finite presentability after Theorem 5.2 of his 2020 paper. De Witt and Elliott proved finite presentability of the total monoid for all parameters and finite generation of its unit group (Theorem 6.10 and Lemma 6.1 of their revised preprint). Their Section 7 restates the partial-monoid question. Cirpons, Elliott, Levine and Mitchell established the one-dimensional partial and inverse monoid results (Theorem 3.12 and Theorem 4.23, respectively). In particular, their Definition 2.2, Lemmas 2.3 and 2.8(c,e) and Lemma 2.9(c) already give the one-dimensional cone-count invariant, residue matching, extension of partial bijections, and stabilizer factorization. The argument below generalizes these elementary geometric facts and uses a different finite-relator construction, with arbitrary clopen domain idempotents, preimage transport, and local equality.

## 2. Statement and elementary geometry of the monoids

For positive integers n,r and k≥2, put A={0,...,k−1}, C=(A^ω)^n, X={1,...,r}×C. A cone is specified by a root and a tuple of n finite words. It consists of all points with that root and those respective prefixes. A prefix replacement from one cone to another replaces all n indicated prefixes and the root, leaving all n infinite suffixes unchanged.

Define P= nM_{k,r} to be the monoid of all partial functions on X given by a finite table of prefix replacements on pairwise disjoint cones, with the empty function included. Elements are partial functions, not formal tables. When r=1, this is precisely Birget's Definition 3.17: finite joinless codes are exactly finite sets of pairwise disjoint product cones. A table defines a right-ideal morphism by taking its product-cone rows on finite word tuples. Conversely every finite joinless-domain right-ideal morphism yields the indicated table on infinite tuples. If a normal image-code form is wanted, refine all output cones to a sufficiently fine common product grid, and correspondingly refine each input cone; this makes all distinct image cones pairwise disjoint. Thus there is no restriction due to redundancies or overlapping original images.

Use function order right-to-left: xy=x∘y. Both multiplication of partial maps and all equations below use that order. Write T=tot nM_{k,r} for total elements (domain X) and V=T^× for its group of units. T is the exact total monoid of de Witt–Elliott, and V is the rooted Brin–Higman–Thompson group nV_{k,r}. Indeed, a bijective finite cone table has disjoint images covering X; reversing its table gives an inverse, so it is in V. Conversely units are such bijections.

Every clopen set is a finite union of disjoint cones: use compactness, choose a finite cone cover and pass to a common depth in every coordinate, simultaneously over all roots. Intersections, differences and finite partitions can always be refined into disjoint product cones by this method. The preimage of a clopen set under a finite prefix table is clopen because the map on each domain cone is a homeomorphism onto its image cone. Composition of finite tables is another finite table by subdividing each row at preimages of the next row domains; arbitrary clopen restrictions and finite pieces with disjoint domains also give finite tables.

**Theorem.** For all n≥1, r≥1, k≥2, P is finitely presented as an ordinary monoid. In particular the entire residual n≥2 of Birget's question is affirmative (dimension one already known).

## 3. Finitely many orbits of clopen partitions

For a nonempty clopen U define c(U) as the number of cones in any finite disjoint cone partition of U, taken modulo k−1. Also set c(∅)=0, but distinguish an empty atom from a nonempty atom of residue 0. This count is independent of the partition. Indeed any two finite partitions refine to a common full-coordinate grid of depth L. A cone with prefix lengths l_1,...,l_n subdivides into k^{nL−Σ l_i} grid cones, each congruent to 1 modulo k−1 in count. The grid subfamily for U is uniquely determined by U, proving the assertion. This argument works if k=2, where the residue is the unique zero value.

Conversely, if two nonempty clopen sets U,W have equal residue, choose any disjoint cone partitions with counts s,t. We can increase each count by k−1 as often as needed, by splitting one cone into its k children in a fixed coordinate. Choose a common count at least max(s,t) in their common residue. Pair the refined cones and use prefix replacements. This gives a finite prefix-table bijection U→W with finite prefix-table inverse. The argument does not require U and W to lie in the same root.

For any ordered partition of X into m labelled clopen sets (some sets may be empty), the orbit under simultaneous action of V is characterized by the finite list recording for each labelled part whether it is empty, and its residue if not empty. Necessity follows by subdividing a bijective prefix table into pieces restricting to the clopen part; a bijective table preserves cone count. Sufficiency follows by taking the above bijection on each corresponding pair of nonempty parts and their disjoint union, which is an element of V. In particular:
- V has finitely many orbits on clopen subsets, using the ordered partition (D,X\D);
- V has finitely many orbits on ordered pairs (D,E), using the four labelled intersections of D or its complement with E or its complement;
- for a fixed finite clopen partition A_1,...,A_l of X into nonempty atoms, the subgroup H preserving each atom has finitely many orbits on clopens D: classify D∩A_i and A_i\D for each i by the same data and make each chosen piecewise bijection inside its atom.

If a partition has two nonempty parts D and X\D, its setwise stabilizer K_D={g∈V:g(D)=D} is finitely generated. To see it explicitly choose disjoint cone partitions of D and of its complement, containing s and t cones. Identify the disjoint union of the s cones with s rooted copies of C, by deleting their prefixes and labelling their roots separately; conjugation identifies all prefix-table bijections on D with nV_{k,s}. Similarly for its complement. Every g∈K_D restricts to such bijections, and conversely their disjoint union lies in K_D. Thus


$$
K_D\cong nV_{k,s}\times nV_{k,t}.
$$


Both factors are finitely generated by the cited de Witt–Elliott Lemma 6.1, hence so is K_D. It is not necessary to assume finite generation of an arbitrary subgroup of a finitely generated group.

## 4. A finite list of relators

Fix any finite presentation $\langle S\mid R\rangle$ of T (exists by de Witt–Elliott Theorem 1.2). Every named total map below denotes a chosen word in S representing that map. Equalities between words representing the same total map follow from R. For units g, write g^{-1} for a word representing its actual inverse in T; these words are inverses in any monoid extending the presentation R. This convention does not add infinitely many generators. All relations we will impose are explicitly reduced to finitely many choices.

For D clopen let e_D denote its partial identity. For ∅ and X use symbols z and 1, respectively. Choose one proper nonempty clopen representative D_i for each V orbit, a finite set I. Add a generator e_i for its partial identity, one generator z for the empty map, and impose z^2=z and zx=xz=z for every x∈S∪{e_i:i∈I}. These express the intended zero, and guarantee it is central (indeed absorbing).

For any proper nonempty D choose one unit g_D carrying D_i to D and abbreviate the word g_D e_i g_D^{-1} by E_D; for representatives choose g_{D_i}=1. Set E_∅=z and E_X=1. These E_D are not new generators, but shorthand for words.

Impose the following finite families of relations in addition to R.

**(R1) Stabilizer relations.** For every i, take a finite generating set (including inverses if necessary) of K_{D_i}. For each generator h impose e_i h = h e_i. Since h is a unit already, these imply commutation with every element of K_{D_i}. Thus, if g,g' both carry D_i to D, then g^{-1}g'∈K_{D_i}, and g e_i g^{-1} = g' e_i (g')^{-1} follows. In particular, in the presented monoid we have the exact word equalities


$$
v E_Dv^{-1}=E_{v(D)}\qquad(v\in V,\ D\text{ clopen}).
$$


For empty and whole sets this uses the zero relations and the ordinary unit identities, respectively.

**(R2) Meet relations.** Choose one ordered pair (D,E) of clopens from each of the finitely many V orbits of pairs, and impose


$$
E_DE_E=E_{D\cap E}.
$$


Relations (R1) transport these by unit conjugation to the same equation for every clopen pair (including ∅,X). Thus the intended domain idempotent semilattice multiplication follows algebraically from finitely many relators.

**(R3) Preimage relations.** Fix a generator t∈S, a total finite table whose domain cones U_j form a partition of X. Let W_j=t(U_j) be its corresponding image cones, which need not be pairwise disjoint. Form the finite Boolean algebra of clopen sets generated by W_j, and partition X into its nonempty atoms A_l, including the complement of the union when nonempty. Let H_t⊆V be the subgroup preserving each atom. By Section 3, H_t has finitely many orbits on clopens. For each orbit choose a clopen D and impose


$$
E_Dt=tE_{t^{-1}(D)}.
$$


To prove that these imply the relation for every D, let h∈H_t. Since h preserves every W_j, on U_j the map (t|_{U_j})^{-1} h(t|_{U_j}) is a finite prefix-table unit of U_j. Patching the disjoint U_j yields h'∈V satisfying ht=th'. This uses that each individual table branch is bijective, not that t itself is globally injective or surjective. Thus in the presentation


$$
\begin{aligned}
 E_{h(D)}t
 &=hE_Dh^{-1}t
 =hE_Dt(h')^{-1}\\
 &=htE_{t^{-1}(D)}(h')^{-1}\\
 &=t h'E_{t^{-1}(D)}(h')^{-1}
 =tE_{h'(t^{-1}(D))}
 =tE_{t^{-1}(h(D))}.
\end{aligned}
$$


The two identities ht=th' and h^{-1}t=t(h')^{-1} are identities of total maps, hence consequences of R. The last set equality follows by applying the same identity and using h' bijective: for x, t(x)∈h(D) iff t(h'^{-1}(x))∈D. This proves the claimed lift of the finitely many preimage relations. Induction on the length of a word in S now gives E_Dt=tE_{t^{-1}(D)} for every t∈T.

**(R4) Local equality relations.** For every i construct a total prefix-table map p_i:X→X with image precisely D_i and a total q_i:X→X that is a right inverse on D_i, meaning (p_i q_i)(x)=x for x∈D_i. In detail let D_i have a cone partition of size s≥1. Split a cone partition of X until its number of pieces m≥s. Map the first s distinct input cones bijectively to the s output cones of D_i, and each remaining input cone bijectively to the first output cone. This is a total finite table with image D_i. Define q_i on D_i as the inverse of the s chosen branches; extend by the identity off D_i. These maps are in T regardless of any residue obstruction to a *bijective* map X→D_i. Impose


$$
e_i=p_i q_i e_i.
$$


This holds because p_iq_i restricts to the identity on D_i.

All relation sets are finite: I finite, each K_{D_i} finitely generated, finitely many pair orbits, finite S with finitely many H_t-orbits for each t, and one local equality relation per i. The words E_D appearing explicitly in those finitely many relations have been chosen using actual elements of T. No infinite collection of orbit-dependent generators or equations is concealed.

## 5. Completeness of the relations

Let Q be the monoid of this finite presentation. The natural map Q→P, fixing total maps and sending e_i to the partial identity of D_i and z to the empty map, is well-defined: the added relations have their asserted semantics as partial functions. It is surjective. Indeed any partial finite table f on clopen D extends to a total table t by making it the identity outside D. Then f=t e_D, and e_D is represented by E_D in Q.

Every word of Q can be reduced to the form t E_D with t a word representing an element of T and D clopen. Every generator has that form; for products the algebraic equalities established from (R2), (R3) give


$$
(tE_D)(sE_E)=ts E_{s^{-1}(D)} E_E=ts E_{s^{-1}(D)\cap E}.
$$


This is a proof in the presented monoid Q, not merely an identity checked after mapping to P. No confluence claim is needed.

Suppose two expressions tE_D and sE_C have the same image in P. Because t,s are total, their partial domains are exactly D and C, so D=C and t|_D=s|_D. If D=X, the total words are equal by R. If D=∅, both expressions equal z by the absorbing relations. Otherwise write E_D=v e_i v^{-1}, where v∈V carries D_i onto D. As p_i is surjective onto D_i, the two total maps t v p_i and s v p_i are equal on all X, hence their words are equal by R. Apply (R4):


$$
\begin{aligned}
 tE_D&=t v e_i v^{-1}=t v p_i q_i e_i v^{-1}\\
 &=s v p_i q_i e_i v^{-1}=s v e_i v^{-1}=sE_D.
\end{aligned}
$$


This proves injectivity Q→P, and completes the finite-presentation theorem. In particular no appeal is made to finite presentability passing to arbitrary submonoids or to a quotient by an unspecified infinite congruence.

## Scope

The new residual of the historical question is dimension at least two. No separate count is made for dimension one, the total monoid, or an adjacent embedding application.

## AI Usage
OpenAI Dot developed the finite orbit and finite-relator construction.

## AI Reviewers
A separate OpenAI Dot agent independently checked the original source, orbit classification, stabilizer finite generation, preimage transport, local equality relations, proof of completeness, and related work.
