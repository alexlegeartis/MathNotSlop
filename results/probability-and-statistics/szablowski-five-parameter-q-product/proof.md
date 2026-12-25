# The five-parameter Askey–Wilson product conjecture fails for every nonzero q

## The conjecture

For $-1<q<1$, use the author’s notation $$(z_1,\dots,z_r;q)_\infty
 =\prod_{i=1}^r\prod_{\ell=0}^{\infty}(1-z_iq^\ell),
 \qquad
 A_n(\mathbf a;q)=\int_{-1}^1 f_h(x\mid q)
 \prod_{i=1}^n\phi_h(x\mid a_i,q)\,dx,$$ where $f_h$ is the orthogonality density of the continuous $q$-Hermite polynomials $h_j(x\mid q)$, and $$\phi_h(x\mid u,q)=
 \sum_{j\ge0}\frac{h_j(x\mid q)}{(q;q)_j}u^j,
 \qquad |u|<1.$$ Let $\chi_k$ denote the elementary symmetric polynomial of degree $k$ in $(a,b,c,d,e)$. The third bullet of Section 3.2.1 of Szabłowski (Szabłowski 2011, 2014) asks whether

> $$A_5(a,b,c,d,e;q)=
>  \frac{(\chi_4-\chi_5\chi_1+\chi_5^2;q)_\infty}
>  {\prod_{i<j}(a_i a_j;q)_\infty}.$$

The 2011 preprint gives the question on p. 12; it is retained in the 2014 publication. The author already proved the $q=0$ case (Theorem 2(ii)). Setting a parameter to zero yields the classical four-parameter Askey–Wilson formula. General integral representations are a separate issue, with classical basic hypergeometric precedents (Gasper and Rahman 2004; Cohl and Costas-Santos 2022); we do not claim new formulas for those integrals or resolve the other questions in Section 3.2.1.

## A mixed coefficient

Fix any real $q\in(-1,1)$ and nonzero real $|a|,|b|,|c|<1$. Put $$p=abc,\quad s=a+b+c,\quad t=ab+ac+bc,
 \quad P_5=\prod_{i<j}(a_i a_j;q)_\infty$$ and write $$F(d,e)=P_5 A_5(a,b,c,d,e;q),\qquad
 G(d,e)=(\chi_4-\chi_5\chi_1+\chi_5^2;q)_\infty.$$ We prove the exact Taylor coefficient identity $$\label{main}
 \boxed{[de](F-G)=-\frac{qp^2}{1-q^2}.}$$

Normalize the three-parameter continuous dual $q$-Hahn measure: $$d\mu(x)=(ab,ac,bc;q)_\infty f_h(x\mid q)
 \phi_h(x\mid a,q)\phi_h(x\mid b,q)
 \phi_h(x\mid c,q)\,dx.$$ It is a probability measure by the author’s Lemma 2 in Section 2 of (Szabłowski 2011, 2014). The corresponding $q$-Hermite moment formula (Remark 7) is $$\label{momgf}
 \sum_{j\ge0}\frac{\mathbb E_\mu h_j(X\mid q)}{(q;q)_j}u^j
 =\frac{(pu;q)_\infty}{(au,bu,cu;q)_\infty}.$$ All series and products involved are analytic near zero, with uniform convergence on compact parameter polydiscs; in particular, coefficient extraction under this integral over the compact support is valid.

Writing $Y=2X$, we have $h_1(X\mid q)=Y$ and $h_2(X\mid q)=Y^2-(1-q)$. Euler’s expansion $$(v;q)_\infty
 =1-\frac{v}{1-q}
 +\frac{qv^2}{(1-q)(1-q^2)}+O(v^3)$$ and the reciprocal expansion applied to <a href="#momgf" data-reference-type="eqref" data-reference="momgf">[momgf]</a> yield $$\mathbb E_\mu Y=s-p,\qquad
 \mathbb E_\mu h_2
 =a^2+b^2+c^2+(1+q)t-(1+q)ps+qp^2.$$ Consequently, $$\label{moment}
 \mathbb E_\mu(Y-s)^2=(1-q)(1-t+ps)+qp^2.$$

To extract the actual mixed coefficient, factor the ten pair products into three old pairs, six cross pairs, and the factor $(de;q)_\infty$: $$F(d,e)=(de;q)_\infty\mathbb E_\mu[H(d,X)H(e,X)],
 \qquad
 H(u,X)=\phi_h(X\mid u,q)(au,bu,cu;q)_\infty.$$ Since $$H(u,X)=1+\frac{Y-s}{1-q}u+O(u^2),$$ uniformly on the support, equation <a href="#moment" data-reference-type="eqref" data-reference="moment">[moment]</a> gives $$\label{actual}
 [de]F=\frac{\mathbb E_\mu(Y-s)^2}{(1-q)^2}
 -\frac1{1-q}
 =\frac{-t+ps}{1-q}+\frac{qp^2}{(1-q)^2}.$$

For the conjectured product, $$\chi_4=p(d+e)+tde,\qquad
 \chi_5\chi_1=pde(s+d+e),\qquad
 \chi_5^2=p^2d^2e^2.$$ Thus modulo terms divisible by $d^2$ or $e^2$, its argument is $p(d+e)+(t-ps)de$. The same Euler expansion now yields $$\label{guess}
 [de]G=\frac{-t+ps}{1-q}
 +\frac{2qp^2}{(1-q)(1-q^2)}.$$ Subtracting <a href="#guess" data-reference-type="eqref" data-reference="guess">[guess]</a> from <a href="#actual" data-reference-type="eqref" data-reference="actual">[actual]</a> gives <a href="#main" data-reference-type="eqref" data-reference="main">[main]</a>.

On either coordinate axis $d=0$ or $e=0$, the four-parameter Askey–Wilson identity gives $F=G$. By analyticity, substituting $d=e=\epsilon$ therefore gives $$F(\epsilon,\epsilon)-G(\epsilon,\epsilon)
 =-\frac{q(abc)^2}{1-q^2}\epsilon^2+O(\epsilon^3).$$ For every nonzero $q\in(-1,1)$ this is nonzero for sufficiently small nonzero real $\epsilon$. All pair factors in $P_5$ are nonzero in the real parameter range, so the two original integrals/products differ. In particular one may fix $a=b=c=1/2$ throughout. This proves that the conjectured identity can hold identically in all five parameters only at $q=0$ in the stated interval, where it is already known to hold. The differently normalized classical endpoint $q=1$ is not considered here.

## Related Work

The three- and four-parameter integrals and moment formula are prior in the original article. The classical basic hypergeometric representations are credited to Gasper–Rahman and Cohl–Costas-Santos. The new argument refutes exactly the third bullet, not the neighboring questions; searches through December 2026 found no exact refutation and do not establish priority.

## AI Usage

OpenAI Dot developed the mixed-coefficient argument based on the source’s known three-parameter moment formula and prepared the exposition.

## AI Reviewers

A separate root OpenAI Dot research thread independently checked the original question, the moment expansion, the pair-product factorization and the mixed-coefficient identity for negative as well as positive $q$. This is neither a human review nor a proof-assistant verification.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-ccs" class="csl-entry">

Cohl, Howard S., and Roberto S. Costas-Santos. 2022. “<span class="nocase">Utility of integral representations for basic hypergeometric functions and orthogonal polynomials</span>.” <https://arxiv.org/abs/2108.03275v3>.

</div>

<div id="ref-gr" class="csl-entry">

Gasper, George, and Mizan Rahman. 2004. *Basic Hypergeometric Series*. 2nd ed. Cambridge University Press.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-szv1" class="csl-entry">

Szabłowski, Paweł J. 2011. “<span class="nocase">Askey–Wilson integral and its generalizations</span>.” <https://arxiv.org/abs/1112.4830v1>.

</div>

<div id="ref-sz" class="csl-entry">

———. 2014. “<span class="nocase">Askey–Wilson integral and its generalizations</span>.” *Advances in Difference Equations* 2014: 316. <https://doi.org/10.1186/1687-1847-2014-316>.

</div>

</div>
