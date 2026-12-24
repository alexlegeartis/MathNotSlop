# Nongraph Finn unicycle tracks, with a finite exit bound (Levi–Tabachnikov 2008)
Status: complete proof of the explicitly posed graph clause alone, not an answer to the three other conjectures in the same paragraph. Independent AI mathematical review passed; no external or formal verification.

## Exact sources and scope
Mark Levi and Serge Tabachnikov, 'On bicycle tire tracks geometry, hatchet planimeter, Menzin's conjecture and oscillation of unicycle tracks,' arXiv:0801.4396v1 (28 January 2008) https://arxiv.org/pdf/0801.4396v1#page=21, §3, paragraph 'Oscillations', transmitted to J. Geom. Phys. 59 (2009), 517–527. The authors separately conjecture unbounded height, nongraph behavior (with a parenthetical mention of a vertical tangent), nonembedding, and unbounded curvature. Serge Tabachnikov repeats the first three in Conjecture 3 of 'A Baker’s Dozen of Problems,' published online 19 November 2014, Arnold Math. J. 1 (2015), 59–67, p.64 https://link.springer.com/content/pdf/10.1007%2Fs40598-014-0001-3.pdf#page=6 and official accessible HTML https://armj.math.stonybrook.edu/html-articles/Files-2015-2024/14-01/. Here only the nongraph assertion is proved, in a strictly stronger form than merely a vertical tangent. Menezes 2026 arXiv:2610.10796 answers the distinct closed convex oval Conjecture 4 and has no matching graph-in-a-unit-window result.

## Proof
Let a regular smooth, arclength-parametrized seed be `gamma_0:[0,L] -> R^2`, from (0,0) to (1,0) and infinitely tangent to the positively oriented x-axis as in the sources. The nonstraight case has `L>1` by equality in the triangle inequality. Use the same material parameter s for all iterates `gamma_(j+1)(s)=gamma_j(s)+u_j(s)`, where `u_j=gamma_j'/|gamma_j'|`. Put `lambda_j=|gamma_j'|`. Since `u_j' perpendicular u_j`, `lambda_(j+1)^2=lambda_j^2+|u_j'|^2`, hence all iterates remain regular and every `lambda_j>=lambda_0=1`. Endpoint flatness propagates under the same formula (the unit tangent has the constant e_x jet), giving endpoints (j,0),(j+1,0) with forward tangent e_x.

Suppose all first N+1 iterates j=0,...,N have nondecreasing x coordinate. In particular `u_(j,x)>=0` and `x_j(s)∈[j,j+1]`. For j<N,
`1=∫ lambda_j u_(j,x) ds >= ∫ u_(j,x) ds`,
so `∫(1-u_(j,x)) ds >=L-1`. The material-coordinate update telescopes:
`sum_(j=0)^(N-1) (1-u_(j,x)(s))=x_0(s)-(x_N(s)-N) <= x_0(s) <= 1`.
Integrate to obtain `N(L-1) <= ∫ x_0(s) ds <= L`. Therefore whenever `N>L/(L-1)`, at least one of the seed and its first N iterates has strictly negative x derivative somewhere. It also has positive x derivative near its endpoints, hence a vertical tangent in between.

The stronger nongraph claim follows because a regular arc is locally injective, and on a graph the x projection is injective. Thus if the image were a graph, its x coordinate would be locally strictly monotone, with the sense of monotonicity locally constant on the connected parameter interval. Its distinct increasing endpoint x coordinates force the increasing sense everywhere. This contradicts a negative x derivative. Accordingly the complete concatenated track is not a graph either.

## Nonclaims
No bound on when the first self-intersection occurs and no assertion that it occurs. No unbounded-height or curvature theorem. The proof is insensitive to whether some seed or its early iterates originally fail to be graphs; in that case the conclusion arrives earlier. No formalization.

