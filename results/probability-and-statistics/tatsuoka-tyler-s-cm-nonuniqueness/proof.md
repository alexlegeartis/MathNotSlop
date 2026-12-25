# Proof and provenance

## Original question

> “the S-estimates or CM-estimates themselves are unique with probability 1 when random sampling from an absolutely continuous distribution” (2000, §5, p.1234; includes nonunique population functionals).

The complete proof is in note.tex. The key distinction from a mere multiple-local-minima example is the pairwise lower bound for all locations and scales:
g(|u−μ|/s)+g(|v−μ|/s) ≥ min((v−u)/s−2c,1−δ).
At the displayed feasible scale s0 and central location interval, all distances lie on an exactly affine region of a smooth capped distance loss, giving equality. Every smaller scale is infeasible, and the CM objective at larger scales is bounded by the strictly increasing function D/(2s)−c+log(s). Hence both continua consist of global minima. The probability claim follows from open two-cluster sample sets at every even n and returns to zero of the balanced membership random walk.

Primary source: original 2000 p.1222 Condition 2.1 and Eq. (1), p.1223 Eq. (4)/(5), p.1234 §5, official indexed article DOI10.1214/aos/1015956714. Lopuhaä–Gares–Ruiz-Gazen 2023 Annals p.2424 directly reiterates the S-estimate conjecture; their title/date verified from final published PDF cover. Modern exact-title/author/conjecture searches found no direct closure. Full official Left to Solve 89,138 solved rows exact zero, and actual MathNotSlop main SHA1e3525895 no matching source or semantic result. No claim of absolute firstness. Davies's MVE uniqueness and authors' population results are distinct.

AI review: independent root PASS for source, smooth loss, global lower bound and almost-sure result (25 December 2026). No numerical certificate needed.

## Related Work

The conjecture was repeated in the 2023 paper cited above. Davies's uniqueness result is specific to the MVE, and the original authors' positive uniqueness results for population functionals concern different hypotheses. Searches through 25 December 2026 found no exact counterexample to the stated sample conjecture; no absolute priority claim is made.
