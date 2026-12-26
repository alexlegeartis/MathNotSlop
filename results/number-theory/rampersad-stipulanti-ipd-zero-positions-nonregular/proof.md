# Nonregular zero positions of the inverse period-doubling sequence (2018)

## Result

Let b be the zero-position enumeration of the formal inverse u of the period-doubling sequence. Then b is not k-regular in any integer base k≥2, answering Problem 27 of the final Rampersad–Stipulanti paper.

## Proof

From the original paper the one positions aᵢ have canonical binary language {11}*1 ∪ 1{1,00}*0{11}*1. The original Proposition 16 gives count A(T)=Θ(T^β) with β=log₂φ, φ the golden ratio. Thus u contains infinitely many ones but has density zero and is not ultimately periodic.

All one positions are odd. The zero gaps gₙ=bₙ₊₁−bₙ are 1 or 2. If b is k-regular, g is finite-valued k-regular, hence k-automatic. Morphism 1→0, 2→01 reconstructs u from g. By the nonerasing morphic-image form of Cobham–Durand, because u is also 2-automatic and nonperiodic, k is a power of 2. Then g is 2-automatic and J={n:gₙ=2} is 2-recognizable.

Each aᵢ is preceded by a zero of index jᵢ=aᵢ−i−1. Therefore J={jᵢ}, strictly increasing, and jᵢ=aᵢ−O(aᵢ^β). For m≥5 define Bₘ=5·2ᵐ⁻³, Cₘ=11·2ᵐ⁻⁴. No one-position has prefix 1010, i.e. belongs to [Bₘ,Cₘ): the isolated initial zero would need to be the final zero preceding a string of ones. Bₘ−3 has expansion 100 followed by m−5 ones then 01, which is allowed. Hence the maximum one-position zₘ<Bₘ is within 3 of Bₘ, and its index iₘ=Θ(φᵐ). Taking θ=21/32 between 5/8 and 11/16 ensures that for large m the maximum J element below θ2ᵐ equals Mₘ=zₘ−iₘ−1=Bₘ−Θ(φᵐ), with canonical binary length m.

A regular binary language having length-m words for all sufficiently large m cannot have largest words Mₘ with normalized limit Mₘ/2ᵐ→x and unbounded deficit Mₘ−x2ᵐ. To see this, the sets of DFA states admitting completion to a final state in exactly ℓ steps are eventually periodic, with onset N and period p. Lexicographic greedy choices therefore share a prefix of length m−N for all lengths in a given residue mod p; the infinite limiting greedy word in that residue has value x. This implies |Mₘ−x2ᵐ|≤2ᴺ, a contradiction if the deficit is unbounded.

Intersecting the canonical binary language of J with first five bits lexicographically less than 10101 makes precisely the search j<θ2ᵐ for a word of length m. Its maxima were shown to satisfy Mₘ/2ᵐ→5/8 but (5/8)2ᵐ−Mₘ=Θ(φᵐ)→∞, violating the lemma. Thus J is not 2-recognizable; b cannot be k-regular.

## Scope

[Original 2018 Problem 27, p.20](https://cs.uwaterloo.ca/journals/JIS/VOL21/Stipulanti/stip8.pdf#page=20), first preprint Problem 29. The original binary language and counting theorem, and the previous solution for one positions, are credited. Cobham–Durand is a classical theorem, cited in the source itself. Independent AI mathematical review passed. No human peer review, Lean certification, prize, or absolute priority is claimed.
