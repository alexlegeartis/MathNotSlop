# Critical weak Sobolev remainder with the p-power (1991)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Bianchi and Egnell (1991), p. 19](https://people.dimai.unifi.it/bianchi/lavori/bianchi_egnell_sobolev.pdf#page=2) asked for the general $p$ extension of the bounded-domain weak Sobolev remainder. [Gazzola (2003), Open Problem 5, p. 332](https://gazzola.faculty.polimi.it/one.pdf#page=6) explicitly posed the corresponding endpoint inequality.

## Result and scope

For $1<p<n$, set $p^*=np/(n-p)$ and $q=n(p-1)/(n-p)$. For every open $\Omega\subset\mathbb R^n$ of finite positive volume and every $u\in W_0^{1,p}(\Omega)$,
$$
 \|\nabla u\|_p^p-S^p\|u\|_{p^*}^p
 \ge c(n,p)|\Omega|^{-1/q}
 \left(\sup_{t>0}t\,|\{|u|>t\}|^{1/q}\right)^p .
$$
Here $S$ is the sharp unpowered Sobolev constant. The same estimate holds in the conventional equivalent weak norm for $q>1$. For $q\le1$ it holds with the distribution quasi-norm, but not the set-average expression. The proof retains the integral remainder in [Figalli–Zhang (2022)](https://doi.org/10.1215/00127094-2022-0051) and uses the exterior tail of a centered extremal.

The new conclusion is the subquadratic $p$-power, strengthening the $\max\{2,p\}$ power in [Deng–Tian (2024)](https://arxiv.org/abs/2401.00464v3) and [Zhou–Zou (2026)](https://arxiv.org/abs/2312.15735v3). The Hilbertian and $p\ge2$ cases, general gradient-stability estimates, and earlier sharpness arguments are credited. The related optimal-target Hardy/Lorentz results of Cianchi–Ferone use a different deficit; their 2009 and 2012 articles are discussed on the basis of the published abstracts and Ferone's later account, rather than a reading of their full texts. No new global gradient-stability theorem or separate answer to Gazzola's Open Problem 6 is claimed.

- [Full proof](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)
- [BibTeX citation for this note](CITATION.bib)

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.
