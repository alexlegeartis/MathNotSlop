# Proof summary

**Source:** Borcea, Bøgvad and Shapiro, [arXiv:math/0409353v2, §5.2.2, pp.20–21](https://arxiv.org/pdf/math/0409353v2#page=20), Conjecture 2; 2004 preprint, 2006 journal article.

For \(\theta=5\pi/6\) and \(B(z)=z^2+1-\sqrt3\), use the fixed recurrence
\[
p_{n+5}=(B+i\varepsilon)p_{n+3}-(B-i\varepsilon)p_{n+2}+p_n,\quad
p_j=z^j+(1+2\cos(j\theta))/3-1\quad(0\le j\le4).
\]
It is monic of exact degree \(n\); its quintic characteristic polynomial is irreducible for every nonzero real \(\varepsilon\), because the corresponding quadratic in \(z\) represents a rational function with a simple pole in \(\lambda\).

At the unperturbed base point \(z=1\), five distinct unit roots have phase slopes \(a,-a,0,-b,b\) with \(0<b<a\). For small real \(\varepsilon\), self-inversivity keeps the roots on the unit circle throughout a real interval. Uniform logarithmic-modulus expansion gives a unique dominant root above and below that interval, so it is a smooth maximal-modulus equimodular arc. The continued extreme modal amplitudes are bounded away from zero; therefore all zeros in a fixed local tube have imaginary parts \(O(1/n)\), uniformly in small \(\varepsilon\).

Joint compact-torus phase recurrence supplies \(n_\ell\to\infty\) with every root's \(n_\ell\)-th power at the base point approaching one. After the rescaling \(z=1+w/(a n_\ell)\), the limiting functions at \(\varepsilon=0\) are \((1+2\cos w)/3\) for degree \(n_\ell\) and \((1+2\cos(5\pi/6+w))/3\) for degree \(n_\ell+1\). The first has a consecutive pair at \(2\pi/3,4\pi/3\); the second has no zero in that interval or in a slightly expanded vertical rectangle. Uniform perturbation and Rouché preserve the pair and empty rectangle for one fixed nonzero \(\varepsilon\) and large \(\ell\). The \(O(1/n)\) confinement proves that projections of all zeros on the tested normal fibers are accounted for. Thus the original interlacing fails infinitely often.

The companion two-mode theorem counts all local zeros through the phase equation \(nw-\log(-A_2/A_1)=2\pi i k+O(q^n)\) and derives uniform strictly positive interlacing gaps. It does not repair multi-mode arcs.

The complete quantitative analytic proof is in [note.tex](note.tex). Classical dominant-root and limiting-set methods of Beraha–Kahane–Weiss and Sokal are credited. Scope is the original universal Conjecture 2 only, not a generic two-mode theorem or fixed special real-polynomial examples.

**AI Usage:** mathematical research and proof by an OpenAI Dot research agent.

**AI Reviewers:** independent root Dot review passed the source scope, recurrence and irreducibility, unit-root perturbation, uniform tube, modal expansion, phase recurrence and Rouché/fiber argument. No human or Lean certification is claimed.
