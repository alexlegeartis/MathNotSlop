# Commutativity from linear combinations of commuting idempotents (2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The question

In the final paragraph of [Danchev (2018), p. 143](https://matstud.org.ua/texts/2018/49_2/138-143.pdf#page=6), Danchev asks whether a ring is necessarily commutative if its elements are finite sums or linear combinations of mutually commuting idempotents. His [2019 paper, p. 16, Conjectures 1 and 2](https://dspace.nplg.gov.ge/bitstream/1234/355831/1/AndriaRazmadzisMatematikisInstitutisShromebi_2019_Tomi-173_N1.pdf#page=19) states the versions for sums and for integer linear combinations, including a fixed common number of summands.

**Theorem.** Let $R$ be an associative ring, possibly nonunital. Suppose each $x\in R$ is a finite integer linear combination of pairwise commuting idempotents. Then $R$ is commutative.

## Proof

Assume first that $R$ has an identity. Given a representation $x=\sum_{i=1}^m a_ie_i$, with integers $a_i$, commuting $e_i$, and $e_i^2=e_i$, set

$$
p_S=\left(\prod_{i\in S}e_i\right)\left(\prod_{i\notin S}(1-e_i)\right),
\qquad c_S=\sum_{i\in S}a_i
$$

for all subsets $S$ of $\{1,\ldots,m\}$. Empty products mean $1$. The products are idempotent, and $p_Sp_T=p_Tp_S=0$ for $S\ne T$: an index in the symmetric difference contributes a factor $e_i(1-e_i)=0$. Expanding the product of $e_i+(1-e_i)$ gives $\sum_Sp_S=1$ and also $e_i=\sum_{S\ni i}p_S$. Hence

$$
x=\sum_Sc_Sp_S,\qquad xp_S=p_Sx=c_Sp_S.
\tag{1}
$$

Now let $f$ be any idempotent, let $r\in R$, and apply (1) to $x=fr(1-f)$. We have $fx=x$ and $xf=0$. For every $S$, define $t_S=c_Sp_S=xp_S=p_Sx$. Thus $ft_S=t_S$, $t_Sf=0$ and $p_St_S=t_S$. Integer coefficients commute with every element, so

$$
\begin{aligned}
t_S&=p_St_S=p_Sft_S=p_Sf(c_Sp_S)\\
&=(c_Sp_S)fp_S=t_Sfp_S=0.
\end{aligned}
$$

No commutation of $p_S$ with $f$ is assumed. Summing gives $fr(1-f)=0$. Applying this result with the idempotent $1-f$ yields $(1-f)rf=0$. Then $fr=frf=rf$. Every idempotent is central, and so is every integer linear combination of idempotents. The ring is commutative.

For a nonunital ring, integer multiplication means repeated addition. Embed it as an ideal in the ring $\mathbb Z\oplus R$ with identity $(1,0)$ and multiplication

$$
(n,r)(k,s)=(nk,ns+kr+rs).
$$

For a representation of $x\in R$, perform the same Boolean refinement in this ring. All $p_S$ with $S\ne\varnothing$ belong to $R$ and $c_\varnothing=0$. Equation (1) therefore supplies all the identities needed for the calculation above. Set $x=fr-frf$ for an idempotent $f\in R$ and $r\in R$. The relations $fx=x$, $xf=0$ hold, so the calculation gives $fr=frf$. Apply it in the opposite ring, whose multiplication reverses the order of factors, to deduce $rf=frf$. Thus all idempotents, and then all elements, are central. $\square$

## Related work and scope

[Hirano and Tominaga (1988)](https://doi.org/10.1017/S000497270002668X) settled the two-idempotent case. [Danchev and Nasibi (2016), pp. 81–93](https://annales-math.elte.hu/annales59-2016/Annales_Universitatis_Scientiarum_Budapestinensis_de_Rolando_Eotvos_nominatae_Sectio_Mathematica_2016_TOMUS_LIX.pdf#page=81) introduce idempotent sum numbers and $n$-thin rings without pairwise commutativity of the summands; their Definitions 1 and 3, Theorem 3.14 and Section 4 concern a different setting. [Deka and Saikia (2024), Proposition 3.6](https://doi.org/10.56947/amcs.v21.251) establish polynomial, primary-factor and radical constraints for fixed numbers of commuting idempotents, including reduced prime-characteristic factors. Those results are not new here. Boolean refinement and Peirce corners are standard; the argument combines them to kill each off-diagonal expression directly without any characteristic or reducedness assumption. The proof covers both formulations of Danchev's question and the related [2018 nonunital formulation](https://math.stackexchange.com/questions/3013336/rings-in-which-each-element-is-a-sum-of-n-commuting-idempotents). It does not claim the separate fixed-sign structural classifications.

**AI Usage:** OpenAI Dot developed the proof and drafted this note.  
**AI Reviewers:** A separate OpenAI Dot researcher independently verified the proof, original formulations, and related work, including the complete 2016 antecedent.
