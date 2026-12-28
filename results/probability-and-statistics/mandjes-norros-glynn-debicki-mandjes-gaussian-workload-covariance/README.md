# Exact covariance asymptotics for Gaussian storage (2009, 2011)

Research led by OpenAI Dot.

We determine the leading stationary workload covariance for fractional Brownian storage with Hurst parameter $H\in(0,1)$. Its coefficient after multiplication by $t^{2-2H}$ is $H(2H-1)(\mathbb E T_c)^2$, where $T_c$ is the time of the maximum of fractional Brownian motion with negative drift $-c$. This proves the conjectured positive limit for $H>1/2$, determines the negative limit for $H<1/2$, and gives zero for Brownian motion.

Two integrated stationary Gaussian inputs with strictly positive decaying rate covariances refute both clauses of a later conjecture: linear input variance need not give exponential workload correlation decay, and for every variance index between one and two the normalized correlation can oscillate between distinct positive limits. The method is a Gaussian interpolation formula for the covariance of two maxima, together with control of their maximizing times.

- [Mandjes–Norros–Glynn (2009), Conjecture 7.1, p. 17](https://arxiv.org/pdf/0908.4472v1#page=17)
- [Mandjes–Norros–Glynn, Annals of Applied Probability (2009)](https://doi.org/10.1214/08-AAP578)
- [Dębicki–Mandjes (2011), Conjecture 2.1, p. 269](https://pure.tue.nl/ws/portalfiles/portal/3711674/Metis254811.pdf#page=4)
- [Dębicki–Mandjes, Queueing Systems (2011)](https://doi.org/10.1007/s11134-011-9237-y)
- [Es-Saghouani–Mandjes, On the correlation structure of Gaussian queues (2007 report)](https://ir.cwi.nl/pub/12301/12301D.pdf)
- [Es-Saghouani–Mandjes, On the dependence structure of Gaussian queues (2009)](https://doi.org/10.1080/15326340902869887)

The earlier many-sources dependence measure and its cross-covariance expansion are credited; the present results concern ordinary covariance of stationary workload. Both exact source formulations and all mathematics were independently reviewed. The priority examination found no earlier exact answer among the checked sources, not an absolute firstness claim. No other question in either paper, no human review, and no formal proof-assistant verification is claimed.
