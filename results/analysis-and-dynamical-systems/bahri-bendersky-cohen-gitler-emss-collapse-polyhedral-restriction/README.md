# Eilenberg–Moore Collapse Can Fail Under Polyhedral Restriction (2013)

## Original question

A. Bahri, M. Bendersky, F. R. Cohen and S. Gitler, [*On problems concerning moment-angle complexes, and polyhedral products*](https://mathnet.ru/php/getFT.phtml?jrnid=mmo&paperid=547&what=fullt&option_lang=eng), Trudy Moskov. Mat. Obshch. 74 (2013) 247–264, Question 5, p. 255; [English translation](https://doi.org/10.1090/S0077-1554-2014-00215-6).

Does collapse at \(E_2\) of the Eilenberg–Moore spectral sequence for \(f:X^m\to B\), with simply connected base \(B\), imply collapse after restriction to \(Z(K;(X,*))\to B\)?

## Result

No, over every coefficient field. Set
\[
X=(S^2\vee S^2)\cup_{[\iota_1,[\iota_1,\iota_2]]}e^5,
\]
take \(f:X^2\to X\) to be projection and \(K\) two isolated vertices. The spectral sequence for the product projection collapses by freeness over \(H^*(X;k)\). For the restricted wedge projection \(X\vee X\to X\), the \(E_2\)-term has total-degree-five dimension \(17\), whereas the actual homotopy fiber has degree-five cohomology dimension at most \(15\), due to the killed Samelson bracket. Thus the restriction cannot collapse even in this simple finite CW example.

## Scope and related work

This answers Question 5, not the distinct toric Question 4. The half-smash fiber description (see [the 2013 MathOverflow discussion](https://mathoverflow.net/questions/134814/what-is-the-homotopy-fiber-of-a-fold-map)) and known path-loop noncollapse are explicitly credited. Al-Raisi's [2014 dissertation](https://hdl.handle.net/1802/28864), Chapter 7, concerns calculations for the particular map \(DJ(K)\to BU(n)\); it does not give the present restriction counterexample. No absolute novelty claim.

## Files

- `note.tex`: manuscript.
- `refs.bib`: bibliography.
- `proof.md`: readable mathematical proof.

## AI Usage and Reviewers

OpenAI Dot developed and wrote the counterexample. A separate OpenAI Dot researcher independently audited the all-field calculation, convergence, topology of the homotopy fiber, exact primary source and relevant prior work. No formal proof-assistant verification is claimed.
