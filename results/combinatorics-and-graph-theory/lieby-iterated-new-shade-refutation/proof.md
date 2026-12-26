# Original question

Lieby (1999), p. 184, Open Problem 9.4 asks whether the recursively iterated new-shade lower bound (9.2) holds for every squashed antichain with lowest rank ℓ and target rank k>ℓ. Write N for the one-step new-shade and F_j(t) for the initial colex family of t j-sets. Our examples have ℓ=k−2, so the proposed bound reduces to |N^(k)(A)| ≥ |N F_(k−1)(p_(k−1)+|N F_(k−2)(p_(k−2))|)|. There is no nonflat assumption in OP9.4.

# Proof

Colex-last j-subset of C consists of its j largest elements; C belongs to the new-shade of B (|B|=j<k) iff B is that subset. For B nonempty there are binom(min(B)−1,k−j) such C. Distinct antichain members give disjoint contributions because two largest-element subsets of the same C are nested.

Let r=k−1≥3, m≥r+2, n=m+1. A_r consists of every r-subset of [m] except colex-last U={m−r+1,…,m}. A_(r−1) is obtained by adjoining m+1 to each of the first r colex (r−2)-sets; other ranks empty. Every rank-(r−1) subset of [m] has m−r+1≥3 upper extensions, at most one omitted. Thus the lower shadow is exactly the first binom(m,r−1) sets, the displayed lower members are exactly the next r sets, and the total family is a squashed antichain. Incomparability holds since the lower sets all contain m+1 but upper sets do not.

F_(r−1)(r) consists of all (r−1)-sets of [r], so its new-shade is just [r]. The right side in (9.2) is therefore |N F_r(binom(m,r))|=binom(m,r+1). The upper contribution is binom(m,r+1)−(m−r), because omitting U removes exactly the extensions obtained by adding any element smaller than its minimum. The lower contribution δ_r is 1 if r=3, since only singleton 3 among the first three singletons allows choosing two smaller elements. For r≥4 it is zero: the first r−1 underlying (r−2)-sets are all such subsets of [r−1], each minimum≤2, and the next is {1,…,r−3,r} with minimum 1. In either case these lower contributions are disjoint from upper ones. Thus the deficit is m−r−δ_r>0, unbounded for fixed r. With r=3,m=5 the family is nine triples of [5] other than 345, and pairs 16,26,36; the left side equals 4 (1234,1235,1245,1236), the right equals 5.

# Scope and prior work

Only OP9.4 is answered. This is not a refutation of conditional Theorem 9.5, nor of the flat antichain theorem established by Kisvölcsey (2006). Lieby's OP9.10 and OP9.12 are separately addressed in existing SLOP notes; neither is counted here. The main catalogue and direct complete LTS/Vibe snapshots were checked before the substantive attempt and on completion, with no matching entry; targeted indexed searches of modern literature and archives likewise returned none. Archive access/indexing is not necessarily exhaustive.

# AI Usage

OpenAI Dot identified the exact thesis problem, derived the colex-last-subset test, checked tiny colex profiles and developed the parametric construction and proof.

# AI Reviewers

Separate OpenAI Dot mathematical and source audit passed the literal question and definitions, the six-element example, general squashedness, disjointness and exact arbitrary-rank deficit.

