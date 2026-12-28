# Sharp growth deficit for doubled-pattern avoidance (2007)

## The question

A nonempty pattern is doubled if each variable appearing in it occurs at least twice. An occurrence is a contiguous factor obtained by a nonerasing substitution, with the same replacement for each occurrence of a variable and no injectivity restriction. Let A_n(m,S) count words of length n on an m-letter alphabet avoiding a fixed finite doubled family S. Bell and Goh, [author manuscript dated 8 January 2007, Corollary 3 and §5 Question 2](https://www.math.uwaterloo.ca/~jpbell/patternavoid1.pdf#page=15), define Γ(m,S)=m−lim A_n(m,S)^(1/n), which tends to L=1 if S contains the square pattern xx up to renaming and L=0 otherwise. Their question asks the rate of that convergence and an exact asymptotic estimate of Γ−L. We give that estimate for every fixed finite doubled family.

## Theorem

Let S be a fixed nonempty finite set of nonempty doubled patterns. Two patterns related by a variable renaming are identified. Write r(p)=|p|−v(p), where v(p) is its number of occurring variables. If S does not contain x², put r=min_{p∈S}r(p) (then r≥2), and c=the number of distinct variable-renaming classes in S attaining r. Then

Γ(m,S)=c m^{1−r}(1+O_S(m^{-1/2})).

If S contains x², then

Γ(m,S)=1+m^{-1}(1+O_S(m^{-1/2})).

In particular both cases yield the exact equivalent of Γ(m,S)−L. All parameters in S are fixed as m→∞. The result does not assume distinct images of distinct variables.

## Proof

Write A_n for the number of S-avoiding words of length n on an m-letter alphabet; A_0=1. The language is factorial (closed under taking factors), so A_{n+t}≤A_n A_t. Thus its exponential growth α(m,S)=lim A_n^{1/n}=inf_{n≥1}A_n^{1/n} exists (with 0 allowed). We prove two matching bounds.

### 1. Suffix deletion

Suppose a prefix of length n−1 is valid. Appending a letter gives m candidate extensions (or m−1 when avoiding adjacent equal letters, for n≥2). Every invalid extension has some forbidden factor as a suffix. If F_ℓ is a list of possible forbidden suffixes of length ℓ, then there are at most |F_ℓ| A_{n−ℓ} bad extensions having such a suffix: prefix of length n−ℓ is valid, and the suffix determines the rest. In particular with f_ℓ any upper bound on the number, and b baseline choices per extension,

 A_n ≥ b A_{n−1}−Σ_{ℓ=1}^n f_ℓ A_{n−ℓ}.

For b=m−1, n=1 also satisfies A_1≥bA_0 when all patterns doubled; adjacent equal letters have already been excluded, so only longer proper forbidden suffixes should be counted. If λ>0 and b−Σ_{ℓ≥1} f_ℓ λ^{1−ℓ}≥λ, induction gives A_n≥λ A_{n−1} for all n≥1; the induction uses A_{n−ℓ}≤λ^{1−ℓ}A_{n−1}. In particular α≥λ. All sums below converge for λ near m and m sufficiently large.

### 2. Lower growth bound without the square-variable pattern

Choose one representative p for each renaming class in S. Let the multiplicities of its k variables be t_1,…,t_k≥2, and let ℓ_i≥1 be the associated image lengths. The length of an image is d=Σ_i t_i ℓ_i; the number of possible images is at most m^{Σ_i ℓ_i} (not necessarily injective). Count all such images, possibly with repetitions, to bound f_d. Then for λ=m−O(m^{-1}) the suffix cost is bounded by

 Σ_{d≥1} f_d λ^{1−d}
 ≤ Σ_{p∈S/classes} λ ∏_{i=1}^{k} (m/λ^{t_i})/(1−m/λ^{t_i}).

For fixed p, since t_i≥2 and λ/m=1+O(m^{-2}), this product times λ is m^{1−r(p)}(1+O_S(m^{-1})). Terms of minimum rank sum to c m^{1−r}(1+O_S(m^{-1})); all other terms cost O_S(m^{-r}). Choose λ=m−c m^{1−r}(1+m^{-1/2}), valid for large m. The total suffix cost is at most m−λ, and the induction with b=m gives α≥λ, hence Γ≤c m^{1−r}(1+m^{-1/2}).

### 3. Upper growth bound without the square-variable pattern

In an i.i.d. uniform random word of length B=⌊√m⌋ (m large), look for all unit-length substitution occurrences of the c minimum-rank representatives. No restriction that variable letters be distinct is imposed, so an occurrence of p at a specified starting place imposes exactly the partition of its |p| coordinates into v(p) equality classes. There are exactly m^{v(p)} ways to assign symbols to those classes, and its probability is m^{-r}. The number of all events is cB−O_S(1).

For two distinct events with overlapping windows, use the union of their positions, treating all unmentioned coordinates as singleton classes, and join their two equivalence relations. For any partition, its rank is (#positions)−(#classes); including constraints can only increase rank, strictly if a new pair of formerly different classes is merged. Both event partitions have rank r. If their join also had rank r, it would equal both partitions. Since the pattern is doubled, its set of nonsingleton coordinates is exactly its whole window. Equal partitions would therefore force identical windows and identical equality classes on them, i.e. identical representatives at the same place, contrary to distinctness. Thus the join has rank at least r+1. The joint equality-event probability is exactly m^{−rank}, since class labels can again be assigned independently. Each overlapping event pair thus has probability ≤m^{-r−1}. There are O_S(B) overlapping pairs because the templates have bounded lengths. For disjoint windows, events are independent with probability product m^{-2r}; there are O_S(B²) such pairs.

The first two Bonferroni terms give a lower bound for P(at least one event) of

 (cB−O_S(1))m^{-r}−O_S(B m^{-r−1}+B² m^{-2r})
 = c B m^{-r}(1−O_S(m^{-1/2})),

where r≥2 and B≈√m. Every valid block avoids all these events. Hence A_B≤m^B(1−c B m^{-r}(1−O_S(m^{-1/2}))). Fekete's infimum formula and (1−u)^{1/B}≤1−u/B, 0≤u≤1, yield

 α≤m−c m^{1−r}(1−O_S(m^{-1/2})).

Combine with §2 for the first formula.

### 4. Lower growth bound when the square-variable pattern occurs

Adjoin a restriction forbidding adjacent equal letters; it is already implied by x². At every extension except the first there are then m−1 possible letters. A valid proper word (no adjacent equal letters) has no forbidden doubled-pattern factor of length 2 or 3: length 2 would be identical adjacent letters and a doubled image of length 3 must be aaa. At length 4, every doubled-pattern image has at most 2 independent image coordinates. The only possible proper word whose letters are all doubled is abab with a≠b, of which there are m(m−1). Indeed all letters appearing in a doubled-pattern image must occur at least twice, because every position in each variable image is replicated at least twice. With four positions, either one single letter repeated or two letters occurring twice each, and a proper word in the latter case alternates. All abab are forbidden because they are substitutions of x² using a two-letter image. Thus f_4=m(m−1), f_d=0 for d<4, and for d≥5 there is a uniform bound

 f_d ≤ C_S(d+1)^{K_S} m^{⌊d/2⌋},

where K_S can be the maximum number of variables in S. This follows by choosing positive image lengths satisfying Σ t_i ℓ_i=d and then assigning at most Σ ℓ_i≤⌊d/2⌋ free image coordinates.

Let λ=m−1−m^{-1}(1+m^{-1/2}). The cost of the length-4 suffixes is m(m−1)λ^{-3}=m^{-1}(1+O(m^{-1})); the tail d≥5 costs O_S(m^{-2}). To see the latter, λ≥m−2 and group d=5+2j and d=6+2j for j≥0. In each parity the first term is O_S(m^{-2}); the bound for further terms is that times a fixed polynomial in j times [m/(m−2)^2]^j, which has uniformly bounded sum. This proves m−1−Σ f_d λ^{1−d}≥λ for large m. Suffix deletion §1 gives α≥m−1−m^{-1}(1+m^{-1/2}).

### 5. Upper growth bound when the square-variable pattern occurs

Consider proper-letter blocks of length B=⌊√m⌋ *following a specified preceding symbol*. Generate each next letter uniformly from the m−1 letters different from its predecessor. This gives exactly (m−1)^B equally likely blocks conditioned on any preceding symbol. Let p=(m−1)^{-2}. Each event of an abab factor within the block has probability p even conditioned on the history before it starts: after its first two positions, positions three and four are required equal to the first and second respectively, and each required symbol is a permitted choice with conditional probability 1/(m−1).

There are B−3 events. For two starting places with disjoint windows, condition on the complete history up to the second start: the conditional event probability is p regardless of the previous letters (or condition before the second start; relabeling also gives this), so the intersection probability is p². For shifts of 1, 2 or 3, the joint event probability is at most (m−1)^{-3}. Explicitly shift 1 imposes alternating letters over five positions, hence three forced subsequent choices after the initial two. Shift 2 imposes alternating over six positions, hence four forced subsequent choices. Shift 3 shares only one letter and the second event imposes two further choices after its freely chosen second letter, hence four forced subsequent choices in total. These estimates hold for every specified preceding symbol. There are O(B) overlapping pairs and O(B²) disjoint pairs, so Bonferroni gives P(any alternating square within the block)≥

 (B−3)p−O(B(m−1)^{-3}+B²p²)=B p(1−O(m^{-1/2})).

Consequently among blocks extending any given nonempty valid prefix, at most

 (m−1)^B [1−B p(1−O(m^{-1/2}))]

are valid (other forbidden factors or factors across the boundary only reduce this number). Start with one free letter and concatenate k such blocks. The total number of valid words of length 1+kB is at most m times the kth power of this uniform bound. Take kth roots, then the growth limit, followed by the inequality (1−u)^{1/B}≤1−u/B. We obtain

 α≤(m−1)[1−p(1−O(m^{-1/2}))]
 =m−1−m^{-1}(1−O(m^{-1/2})).

Combine with §4. This completes the proof.


## Examples and Related Work

For S={aabb,abab}, the two distinct equality partitions have rank two and Γ~2/m; adding a renaming does not change it. For one doubled pattern in which k≥2 variables each occur exactly twice, Γ~m^{1−k}. Higher multiplicities give the corresponding larger rank. If xx occurs, additional fixed doubled templates cannot change the first-order correction to one.

The suffix-deletion argument is a combinatorial form of the power-series lower-bound technique of [Bell–Goh (2007)](https://doi.org/10.1016/j.ic.2007.02.004). Related developments include [Rampersad (2011)](https://doi.org/10.37236/621), [Ochem (2016), §2](https://doi.org/10.37236/5618), [Lane (2015), §2.4](https://scholarcommons.sc.edu/etd/3689/) and the general criterion of [Bui–Rosenfeld (2025), Theorem 1](https://arxiv.org/pdf/2410.19654v2#page=2). In particular, Lane obtains a multiplicity-sensitive product lower bound for one template; the lower technique is not new here. The matching estimate for arbitrary fixed finite doubled families comes from counting minimal-rank partitions and bounding their intersections.

Individual power-avoidance asymptotics, including sharper results for the square-only specialization, were previously studied by [Shur (2014)](https://doi.org/10.1007/s00224-013-9512-x), [Rosenfeld (2021)](https://doi.org/10.1007/s00224-021-10040-1) and [Bui–Rosenfeld (2025)](https://doi.org/10.4230/LIPIcs.MFCS.2025.32). These special cases are included for completeness, not asserted as new results. Ochem [§5](https://emis.de/ft/35843#page=7) answers the distinct Question 3 negatively. Question 1, which permits arbitrary avoidable patterns, is not addressed.

## AI Usage

OpenAI Dot developed the proof and prepared the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original 2007 manuscript, both cases of the proof, and scoped prior work. No human peer review or formal proof-assistant verification is claimed.
