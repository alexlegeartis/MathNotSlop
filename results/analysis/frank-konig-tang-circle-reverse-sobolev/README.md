# Finiteness and relaxed attainment of reverse Sobolev inequalities on the circle (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Frank, König and Tang (2021), p. 4](https://arxiv.org/pdf/2105.05141v1#page=4), left open whether the sharp reverse Sobolev infimum is finite on the circle for $s>5/2$ with $s-1/2$ nonintegral. Their Theorem 2 excludes strictly positive minimizers and gives $-\infty$ in dimensions at least two. On [p. 5](https://arxiv.org/pdf/2105.05141#page=5), they ask about relaxed minimizers with zeros and integrable inverse powers.

## Result and scope

Put $t=s-1/2$, $\lambda_\ell=\Gamma(\ell+t+1)/\Gamma(\ell-t)$, and
$$
 a[u]=2\pi\sum_{k\in\mathbb Z}\lambda_{|k|}|\widehat u_k|^2,\qquad
 L(u)=\int_{\mathbb T}u^{-1/t}\,d\theta.
$$
For every $t>2$ nonintegral,
$$
 -\infty< I_{2s,1}:=\inf_{u\in H^s(\mathbb T),\,u>0}
                       a[u]L(u)^{2t}<0 .
$$
There exists $u_*\ge0$ in $H^s$ with $\min u_*=0$, $L(u_*)<\infty$ and $a[u_*]L(u_*)^{2t}=I_{2s,1}$. Minimizing sequences are strongly precompact after conformal and scalar normalization. The proof identifies the null space under high-order vanishing conditions using derivatives of the Green kernel, then excludes inverse-density concentration by conformal barycentering.

This resolves the full remaining circle finiteness question and the relaxed attainment possibility. The numerical sharp constant, earlier lower-order results and higher dimensions are not new claims. The Green kernel, conformal action, lower-order vanishing estimates and strict nonattainment are due to the cited antecedents.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.
