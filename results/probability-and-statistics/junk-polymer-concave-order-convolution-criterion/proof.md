# Proof summary

**Source:** Stefan Junk, [arXiv:1811.03684v1, §5.2, pp.18–20](https://arxiv.org/pdf/1811.03684#page=20), Conjecture 5.2 (2018), journal publication 2020.

The source's assumption (A1) is invariance under every pathwise spatial shift, not independent spatial sites. A uniformly shifted periodic first row and deterministic trivial future are permitted, as in the original Proposition 5.1.

Use strictly symmetric unimodal increment laws \(p=(.3,.4,.3)\) and \(q=(.25,.5,.25)\) on \(\{-1,0,1\}\), so \(p\preceq_M q\). For the first environment row \(W_1(i)=1+cS(-1)^i\), with fair sign \(S\) and \(0<c<1\), all later rows one, the partition functions are \(Z_t^p=1-cS/5\) and \(Z_t^q=1\) at every horizon. The negative-square concave test violates the proposed ordering. A spatially geometrically mixing binary sign row also works: correlation \(\rho=2\delta-1\), flip probability \(1-\delta\), and variance difference \(c^2(\rho-1)(11\rho+7)/200>0\) for \(0<\delta<2/11\).

**Exact replacement:** Universal comparison at any fixed horizon is equivalent to \(p=q*r\) for a probability \(r\) on \(\mathbb Z\). Sufficiency is Junk's original Jensen path-convolution argument.

For necessity, reduce \(p,q\) modulo \(N\). If \(p_N\) is outside the convex hull of the cyclic translates of \(q_N\), separate it by a linear functional \(f\), shifted by a constant to be positive. Use the uniformly shifted first row \(f(i+U)\). At \(U=0\) the \(p\)-partition exceeds the maximum possible value of the \(q\)-partition, contradicting convex order via a positive-part affine test. Thus \(p_N=q_N*r_N\) for a cyclic probability \(r_N\).

For compact supports in \([-K,K]\), \(N>6K\) gives a lift with no aliasing: \(r_N\) is supported on shifts representable by integers in \([-2K,2K]\), because the translated support of \(q_N\) must lie in the support of \(p_N\). All sums lie in \([-3K,3K]\), where reduction is injective. For arbitrary support, the cyclic triangle inequality for independent \(Q_N,R_N\) whose sum has law \(p_N\) bounds the tail of the centered \(r_N\)-lift uniformly by tails of \(p,q\). Tightness gives a convergent subsequence, and the sum agrees with its ordinary integer representative on every fixed bounded event for sufficiently large \(N\); its weak limit is consequently \(q*r=p\).

See [note.tex](note.tex) for the full derivation. Classical group-majorization orbit separation (Giovagnoli–Wynn) and the original source sufficiency are credited, not claimed new. No iid spatial or tree-model counterexample is asserted.

**AI Usage:** mathematical research and proof by an OpenAI Dot research agent.

**AI Reviewers:** independent root Dot review passed the source scope, finite cyclic separation, compact no-wrap lift, and general tightness limit. No human or Lean verification is claimed.
