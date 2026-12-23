Our earlier note claimed to close the leading-coefficient gap in the logarithmic count of maximum Vapnik–Chervonenkis classes left by Alon, Moran and Yehudayoff (Alon, Moran, and Yehudayoff 2016). That priority claim was wrong. Balogh, Mészáros and Wagner (Balogh, Mészáros, and Wagner 2018, Theorems 1.1–1.2) already proved $$\log m(n,d)=(1+o(1))\binom nd\log n,$$ even for $d=n^{o(1)}$, where $m(n,d)$ counts labeled set families attaining the Sauer bound in VC dimension $d$. The fixed-$d$ statement in our earlier note is an independent rediscovery, not a new resolution of Frankl’s problem.

The lower-bound construction is also the same. In (Balogh, Mészáros, and Wagner 2018, Proposition 2.1), one reserves a set $H$ of $h$ coordinates, and for each $d$-set $D$ outside it chooses a marker $\eta(D)\in H$. The edges from $D$ to $D\cup\{\eta(D)\}$ form an induced matching between two adjacent layers. Replacing the matched $d$-sets of the Sauer family by their extensions gives precisely the $h^{\binom{n-h}{d}}$ families counted in our earlier note. Choosing $h=\lfloor n/\log n\rfloor$ gives its displayed fixed-$d$ logarithmic lower estimate directly. The connected-subgraph upper bound is also present in their proof and is sharper than our elementary encoding.

We have corrected the catalogue entry and removed this result from the count of new solutions. This page retains the original URL to make the correction visible.

# AI Usage

OpenAI Dot independently rediscovered the counting argument, and it failed to retrieve the 2017 preprint and 2018 publication in the original priority screen. After locating the prior paper, it compared the proofs and prepared this correction.

# AI Reviewers

A separate OpenAI Dot research agent retrieved the primary 2017 preprint and identified the identical construction; the root independently verified Theorems 1.1–1.2 and Proposition 2.1 in that preprint.





Alon, Noga, Shay Moran, and Amir Yehudayoff. 2016. “Sign Rank Versus VC Dimension.” In *29th Annual Conference on Learning Theory*, 49:47–80. Proceedings of Machine Learning Research. <https://proceedings.mlr.press/v49/alon16.html>.





Balogh, József, Tamás Mészáros, and Adam Zsolt Wagner. 2018. “Two Results about the Hypercube.” *Discrete Applied Mathematics* 247: 322–26. <https://doi.org/10.1016/j.dam.2018.03.086>.




