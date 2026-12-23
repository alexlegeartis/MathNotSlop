# Removing Null Exceptions from Higher-Order Jensen Convexity (2011)

[Read the note](note.pdf) · [TeX source](note.tex) · [Original question, p. 1](https://knm.katowice.pl/wyjazdy/conf_07/pliki/problems_and_remarks.pdf#page=1).

**Result.** For any integer n ≥ 1 and any real function on the real line, if its forward difference of order n+1 is nonnegative for almost every pair (x,h) with h positive, then changing the function on a single null set suffices to make the inequality hold for every such pair. The function need not be measurable. This answers Ger’s real-line question; the suggested abstract-ideal generalization is not claimed.

**Proof.** Two independent positive directions give a rational plane through an arbitrary point. All noncentral rows and columns generically satisfy the desired inequality. Uniform polynomial interpolation bounds yield matching limits on its two central axes and a representative that repairs every progression.

**Related work.** [Kuczma (1970)](https://doi.org/10.4064/cm-21-2-279-284) treated the midpoint case. [Ger (1971)](https://doi.org/10.4064/cm-24-1-95-101) treated the polynomial equation, not the inequality. [Adamek (2003)](https://dml.cz/handle/10338.dmlcz/129479) treats λ-convex and Wright-convex functions.

## AI Usage

OpenAI Dot developed the rational-plane proof, including the finite anchor estimates, and drafted the note.

## AI Reviewers

A separate OpenAI Dot run checked the one-dimensional interpolation, uniform bounds, punctured-plane detours and Borel null-set arguments. No Lean certificate or human referee report is claimed.

