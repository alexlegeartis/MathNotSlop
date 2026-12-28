# Local connectedness of the hyperspace of convergent sequences is reversible (2017)

**Original question.** Maya, Pellicer-Covarrubias and Pichardo-Mendoza, *General properties of the hyperspace of convergent sequences*, Topology Proceedings 51 (2018), 143–168, electronically published 15 September 2017, [Question 4.11, p. 156](http://topology.nipissingu.ca/tp/reprints/v51/tp51009.pdf#page=15).

For a Hausdorff space \(X\), write \(\mathcal S_c(X)\) for its hyperspace of nontrivial convergent sequences (as sets including their unique limit), equipped with the Vietoris topology. Assume it is nonempty.

> Is it true that the local connectedness of $\mathcal S_c(X)$ implies that of $X$ for arbitrary spaces $X$ with nonempty hyperspace $\mathcal S_c(X)$?

**Theorem.** \(X\) is locally connected if and only if \(\mathcal S_c(X)\) is locally connected.

**Proof.** The forward implication is Theorem 4.7 of the original paper. Suppose \(\mathcal S_c(X)\) is locally connected. Its Theorem 4.9 says that \(X\) is locally connected at \(x\) whenever a nontrivial convergent sequence has a limit different from \(x\). It therefore remains to prove local connectedness at a point \(p\) known to be a limit of a nontrivial convergent sequence.

Fix an open neighborhood \(U\) of \(p\), and choose a nontrivial sequence \(S\subset U\) with limit \(p\). Let \(\mathcal G\) be a connected open neighborhood of \(S\) in \(\mathcal S_c(X)\) contained in \(\langle U\rangle\). Put \(N=\bigcup_{A\in\mathcal G}A\). Then \(p\in N\subseteq U\). The set \(N\) is open: if \(y\in A\in\mathcal G\), choose a basic Vietoris neighborhood \(\langle V_1,\ldots,V_m\rangle\) of \(A\) contained in \(\mathcal G\), and an index \(i\) with \(y\in V_i\). For any \(y'\in V_i\), the sequence \(A\cup\{y'\}\) remains in that neighborhood, so \(V_i\subseteq N\).

Suppose no connected open neighborhood of \(p\) is contained in \(U\). Recursively separate \(N_0=N\) as
\[
 N_{j-1}=N_j\sqcup W_j,
 \qquad p\in N_j,\quad W_j\ne\varnothing,
\]
with both parts relatively clopen. Each \(N_{j-1}\) is open in \(X\), hence disconnected by the supposition. The \(W_j\) are pairwise disjoint clopen subsets of \(N\), none containing \(p\).

For each \(j\), the condition that a member of \(\langle N\rangle\) meets \(W_j\) is clopen, since its complement is \(\langle N\setminus W_j\rangle\). By definition of \(N\), some member of \(\mathcal G\) meets \(W_j\). Therefore every member does, by connectedness of \(\mathcal G\).

Choose a basic Vietoris neighborhood \(\langle B_1,\ldots,B_\ell\rangle\) of \(S\), contained in \(\mathcal G\), and a finite \(F\subset S\) meeting each \(B_i\). Choose \(W_j\) disjoint from \(F\). Because \(N\setminus W_j\) is an open neighborhood of \(p\), \(S\cap W_j\) is finite and omits \(p\). Consequently \(S'=S\setminus W_j\) is still a nontrivial sequence converging to \(p\), and it remains in \(\langle B_1,\ldots,B_\ell\rangle\) since it contains \(F\). This contradicts the fact that every member of \(\mathcal G\) meets \(W_j\).

The contradiction proves local connectedness at \(p\), and the cited pointwise theorem completes the proof at every point. \(\square\)

## Related Work

García-Ferreira and Rojas-Hernández [Theorem 2.5, arXiv:1510.03788v1 (2015)](https://arxiv.org/pdf/1510.03788v1#page=2) prove the implication for infinite nondiscrete Fréchet–Urysohn spaces, using a related nested clopen separation argument. Our proof adapts it at the known limit using finite deletion and does not require the Fréchet–Urysohn assumption. The original paper already proves the forward implication and the reverse implication for sequential spaces or for spaces admitting two distinct sequence limits. The later chapter of Pellicer Covarrubias, *El Hiperespacio de sucesiones convergentes* (2024), [pp. 95–96](https://repositorio.buap.mx/rdgp/public/inf_public/2024/3/Topologia_y_sus_aplicaciones_10_con_portada.pdf#page=102), also presents that pointwise result and the two-limit case. The contribution is precisely the remaining point in an arbitrary Hausdorff space. No claim concerns local path connectedness.

## AI Usage

OpenAI Dot developed the mathematical proof and carried out the source and literature searches.

## AI Reviewers

The original proof and source were independently reviewed by a separate OpenAI Dot researcher, who also suggested the shorter clopen-deletion proof used here. The scoped priority check is not an exhaustive firstness assertion.
