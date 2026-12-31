# Pebbling Mixed Cartesian Products of Cycles

**Question.** Does the product bound hold for arbitrarily many cycles, including any number of pentagons? See [Herscovici (2008)](https://doi.org/10.1016/j.disc.2007.12.045).

**Answer.** Yes. For $Y=C_{m_1}\square\cdots\square C_{m_k}$, put $p=\prod_i\pi(C_{m_i})$. Then $\pi(Y)\le p$. Moreover, $N$ pebbles with $q$ odd piles suffice to deliver two to a prescribed vertex whenever $N+q>2p$.

**Status:** Proof via reduction to [pentagon powers](../chung-pentagon-powers/), [Herscovici's odd-cycle theorem](https://doi.org/10.1002/jgt.10080) and [Gao and Yin's formula](https://doi.org/10.1016/j.disc.2013.08.024). The pentagon result uses a finite certificate. The bound concerns individual cycle factors, not arbitrary graphs or two arbitrarily grouped subproducts.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

OpenAI Dot developed the argument and assisted in checking the estimates and writing the note.

Correction (31 December 2026). The earlier transfer estimate overlooked arrivals in different odd piles. The proofs of Lemmas 4 and 5 now use total mass, paired transfers within columns, and the general parity bound. The statements are unchanged.
