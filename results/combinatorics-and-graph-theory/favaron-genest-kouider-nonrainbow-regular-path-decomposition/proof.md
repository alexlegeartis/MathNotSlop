# Non-rainbow path decompositions with a perfect central matching (2009)

## Question

Odile Favaron, François Genest, Mekkia Kouider, *Regular path decompositions of odd regular graphs*, first published online May 15, 2009; Journal of Graph Theory 63(2), 114–128 (February 2010), DOI https://doi.org/10.1002/jgt.20413. Exact Problem 6, Section 6, p128, primary article full text https://www.academia.edu/25437460/Regular_path_decompositions_of_odd_regular_graphs (p128, after Problem 5; publisher bibliographic corroboration https://onlinelibrary.wiley.com/doi/10.1002/jgt.20413). It asks, for each odd d≥7, for a simple d-regular graph with a decomposition into d-edge paths whose central edges form a 1-factor but the decomposition is not rainbow-making. Their definition (p117) calls an odd-length path decomposition rainbow-making if edges of each noncentral type form a 2-factor. Theorem 2 proves the corresponding implication for d=5; the source explicitly asks to show failure for every odd d≥7. The question concerns the exhibited decomposition, not impossibility of every rainbow-making decomposition of $G$.

## Result

For every odd d=2k+1≥7, there is a connected simple d-regular graph with 4d+2 vertices and an edge decomposition into d-edge paths whose type-0 edges form a perfect matching, whereas its type-1 edges have degree 3 on one half of its vertices and degree 1 on the other half. Thus the decomposition is not rainbow-making, answering Problem 6 in full.

## Proof

Let q=2d+1 and let the vertices be the pairs (A,x),(B,x), x∈Z_q. The construction uses q translates of a single d-edge path template. Number its vertex positions 0,1,...,d, with central edge between positions k and k+1. Define offsets
 s_{2j}=j,  s_{2j+1}=d−j
for the respective indices up to d. The offsets form a permutation of 0,1,...,d, and their successive absolute differences are d,d−1,...,1. In particular these differences are distinct even modulo q up to sign since q=2d+1.

Assign types T_r∈{A,B} to the positions. For each level ℓ=0,...,k, the symmetric positions about the central edge are (k−ℓ,k+1+ℓ). Assign the ordered pair of types (A,B) except at level ℓ=1, where assign (A,A), and level ℓ=2, where assign (B,B). These exceptions are interior positions because k≥3. Every one of A,B occurs once among the two endpoint positions (level k), and occurs exactly k times among the 2k interior positions (levels 0,...,k−1): compared with all pairs A,B, the two exceptions change the A total by +1−1 and B by −1+1.

For x∈Z_q define the d-edge path P_x with successive vertices
 (T_r,x+s_r)  for r=0,1,...,d,
where coordinates are taken modulo q. The offsets are all distinct, so each path is simple even if some vertex types repeat. Define the graph G to be the union of their edges.

Claim: the paths are edge-disjoint. An edge between positions r−1,r has absolute coordinate difference d−r+1 up to sign modulo q. Different positions have differences 1,...,d, no two equal up to sign modulo q. Thus an unordered edge cannot occur at two different positions, irrespective of vertex types. At the same position, two translated edges are equal either with endpoints in the same order, in which case the translating parameters coincide, or in the opposite order, which forces twice the nonzero coordinate difference to be 0 modulo q. The latter is impossible since q is odd and the difference lies in 1,...,d. This establishes disjointness. No loops arise because every path has distinct vertices. Hence G is simple, and the paths form an edge decomposition.

For any vertex (T,z) and any position r of type T in the template, exactly the path indexed by x=z−s_r contains the vertex at that position. Each interior occurrence contributes two incident edges, and each end occurrence one; all counted edges are distinct by disjointness. Since each type has k interior positions and one end position, every vertex has degree 2k+1=d.

The central edge joins one A-type and one B-type position, so its q translates form a perfect matching between the two fiber sets. The original source defines the type of the edge in position r (edge from vertex r−1 to r) to be |k+1−r|. Type-1 edges are precisely the two edges joining central positions (level 0) to the level-1 positions. The central positions contribute one type-1 incidence to each respective type, and level 1 has two A positions, each contributing one type-1 incidence. By translation, every A vertex has type-1 degree 3 and every B vertex has type-1 degree 1. This is not a 2-factor, so the decomposition is not rainbow-making.

Finally, the last two positions are of type B: the end at level k is B, and the preceding position at level k−1≥2 is B, including the exception at level 2. Their coordinate difference is 1. Thus the last edges of the q translated paths form a cycle through every B vertex. The central perfect matching connects every A vertex to a B vertex, so G is connected. Its vertex count is 2q=4d+2. This concludes the proof.


## Related Work

The source’s Theorem 2 proves the degree-five implication. The new cyclic development answers Problem 6 for every odd degree at least seven and does not exclude other decompositions of the constructed graph.

## AI Usage
An OpenAI research agent derived the cyclic two-fiber construction and checked the exact original question and literature.

## AI Reviewers
Independent OpenAI Dot review verified the full mathematical construction and source scope. No Lean formalization is claimed.
