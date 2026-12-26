# Lower Porosity in the Bilinear Banach–Steinhaus Principle (2013)

The original [Question 18.33, p. 297](https://doi.org/10.18778/7525-971-1.18) asks:

> Can we replace meagerness by (any notion of) σ-porosity in the condition (i) of Theorem 18.28?

Let X,Y,Z be Banach spaces and T_n bounded bilinear maps X×Y→Z with unbounded operator norms. Equip the product with the maximum norm, and set E_N={(x,y): sup_n||T_n(x,y)||≤N}.

Fix (x,y), R>0 and N. For each T=T_n, let M_T be the supremum of ||T(x+a,y+b)|| for ||a||,||b||≤R/2. Signed sums of the four evaluations T(x±a,y±b) give ||T(a,b)||≤M_T; differences of two evaluations give ||T(a,y)||,||T(x,b)||≤M_T. In particular M_T≥R²||T||/4, so choose T with M=M_T>4N. Choose a,b in the half-balls with ||T(x+a,y+b)||>3M/4 and set z=(x+a,y+b).

If ||u||,||v||≤δR, then by expanding and applying those coefficient bounds after rescaling, the difference between T(z+(u,v)) and T(z) has norm at most (8δ+4δ²)M. At δ=1/32 this is less than M/2. Consequently the whole ball B(z,R/32) lies in B((x,y),R) outside E_N. Each E_N is closed, and their countable union is the pointwise boundedness set. It is therefore sigma-(1/16)-lower porous in the source convention. Baire's theorem gives the converse, since the whole Banach product is not sigma-lower porous. Uniformly bounded operator norms give the whole product.

For the fixed-degree polynomial companion, source context, and references see [note.tex](note.tex) or the [PDF](note.pdf).

## Related Work
Jachymski (2005) proved the bilinear meagerness theorem; Olevskii and Strobin considered the linear porosity principle, and Głąb–Strobin studied specialized products. The argument here covers arbitrary bounded bilinear maps. See [references](refs.bib) and the [PDF](note.pdf).

## AI Usage and Review
OpenAI Dot developed the argument and drafted the note; the coordinating Dot independently reviewed the original scope and estimates.
