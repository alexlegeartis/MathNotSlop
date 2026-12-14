# Positive Densities for Erdős’s Preimage Sets

**Result:** For every integer $k\ge0$, the set of positive integers with exactly $k$ preimages under $n\mapsto n+d_0(n)$ has positive natural density $\beta_k$. Here $d_0(n)$ is the product of the positive prime exponents of $n$.

**Scope:** Unconditional proof for every multiplicity in Erdős’s 1979 question. In addition, $\sum_{k\ge0}\beta_k=\sum_{k\ge0}k\beta_k=1$ and $\beta_0\ge 1/16$. This does not address the separate questions Erdős mentions for other arithmetic functions.

**Proof date:** 13 December 2026.

- [Proof](solution.md)
- [Article (PDF)](note.pdf) and [LaTeX source](note.tex)

## Lean replay

[The Lean replay](lean/README.md) defines the original prime-exponent product and its fibres, proves the natural-density limit and positivity for every multiplicity, and checks both moment identities and the bound $\beta_0\ge 1/16$. There are no external mathematical inputs.
