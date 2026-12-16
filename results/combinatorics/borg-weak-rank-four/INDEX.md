# Proof package: Borg’s weak conjecture at rank four

Read `00-manuscript.md` first. It contains the manuscript’s abstract, statement, shared preliminary lemmas and proof outline. Appendices A–E are part of the proof. Appendix F supplies the exact certificate data and verifiers separately.

| Part | File | Coverage |
| --- | --- | --- |
| Main text | `00-manuscript.md` | Finite arbitrary hereditary hosts with \(\mu\ge8\); actual intersecting noncentred two-cover comparison. |
| A | `A-cover-number-four.md` | Competitors with \(\tau(\mathcal F)=4\). Low overlaps and all high clusters, including the mixed overlap-seven branch. |
| B | `B-zero-or-one-supported-triple.md` | \(\tau(\mathcal F)=3\), with no supported three-transversal or exactly one. |
| C | `C-centered-supported-basis.md` | Centered basis \(\mathcal T\) with at least two members; covers every link graph, including both anchor cases of \(2K_2\). |
| D | `D-basis-cover-number-two.md` | \(\tau(\mathcal T)=2\), all support sizes. |
| E | `E-basis-cover-number-three.md` | \(\tau(\mathcal T)=3\), all ordinary triple-basis subclasses and actual host traces. |
| F.1–3 | `F1-3-verifiers.md` | Integer cluster counts, small graph cover maxima, cube peeling, and distinct-anchor calculations. |
| F.4 | `F4-verifiers.md` | All exact checks for Appendix D. |
| F.5 | `F5-verifier.md` | All exact weighted transfer certificates for Appendix E. |

## Reproduce the checks

Save each JavaScript block in F as a separate `.js` file and run `node FILE.js`. There are nine standalone blocks. Each throws on an invalid result. The blocks use only standard JavaScript; bitwise operations, finite-field elimination and BigInt integer comparisons are exact in their stated ranges. Predicate-style additional states in F.3c overapproximate actual graph configurations deliberately.

All nine blocks were rerun from these repackaged notes. Among the reproducible totals: 1,066 bounded cover-type encodings for the small graph table; 63,761 seven-label incidence configurations in Appendix D; and 114 weighted certificates from 25 basis orbits and 58 basis/exceptions orbits in Appendix E. An exact finite check is used only where the corresponding proof appendix reduces the unrestricted parameter to that finite state space.

## Dependency ledger

- Appendices A–E use the ordinary definition of an intersecting family, the host facet lower bound, and the lemmas in Section 2, proved there.
- A additionally uses the absolute 64 bound for \(\tau(\mathcal F)=4\), and Zhang’s Theorem 1.3 only for the cases where all occupied facets lie on nine or ten labels.
- B uses the sharp Lin–Frankl–Wu cross-intersection products and the F.2 small graph count; it does not use any conclusion from C–E.
- C uses Hajnal’s collection lemma for graph minimum covers and its matching consequence (Levit–Mandrescu, Lemmas 2–3), plus explicit small checks in F.2–3. No unsupported or bounded ambient-label assumption is made.
- D is a direct marked-cover classification plus finite trace checks; the local weighted transfer for four sparse types uses the elementary counting argument in E. It does not import any conclusion of E outside those counting mechanics.
- E uses Polcyn–Ruciński’s ordinary maximal-triple classification and checks all relevant subsystems; it does not assume the supported basis itself is maximal on the complete ground.

The conclusion is the weak form (Conjecture 2.2), \(r=4\), and no claim about general Conjecture 2.4. All paths are relative to this proof package.