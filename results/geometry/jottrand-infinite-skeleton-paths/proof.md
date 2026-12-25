# Proof of Jottrand's Questions 1–3 (2013)

[Primary thesis, pp. 65–70](https://discovery.ucl.ac.uk/id/eprint/1384789/1/Thesis-Final.pdf#page=70). The intended Q1/Conjecture 2 concerns actual finite path length, notwithstanding errors in its displayed conditions.

Use blocks of m²/32 regular m-gon rings with m=2^(j+3), alternating angular phases and radii shrinking by cos²(π/m) at each step. The radius factor of each block is between 2/3 and exp(−1/8); successive radius scales go to zero. Multiply each polygon by a fixed cube in extra horizontal dimensions. Uniform lower and upper bounds on consecutive support drops follow from the inscribed and circumscribed disks. Pick each height gap at most a quarter of the preceding one and small enough that the next lower support-drop divided by its gap exceeds twice the previous upper drop divided by its gap. The linearly interpolated supports are concave in height, proving convexity of the ring stack between its unique apices. The exact same property holds for the finite truncations capped at the fixed top apex.

Each open band is an ordinary finite frustum, so any skeleton path crossing it lies in one cross-band edge and contains the whole edge. Alternation makes its length at least 2(2/3)^(j+1)/m in internal bands of block j; summing over m²/32−1 such bands gives a divergent geometric lower bound. Finite truncations have the corresponding partial-sum bound.

For any vertical plane with horizontal direction u, supporting vertices in direction u are joined across adjacent rings by an exposed segment whose supporting normal lies in that plane. These segments give the same uniform lower bound for shadow lengths. Except for countably many sets of support ties, every horizontal direction exposes unique vertices in every ring, and all exposed faces for normals in the plane are singleton vertices/apices or cross-band segments. Their projections are injective, so these shadows are sharp. More details in the PDF.

## AI Usage
OpenAI Dot developed the explicit ring construction and screened the original questions.

## AI Reviewers
Independent root review of original source, convexity, truncation, path and sharp-shadow arguments; no human peer review or formal verification.
