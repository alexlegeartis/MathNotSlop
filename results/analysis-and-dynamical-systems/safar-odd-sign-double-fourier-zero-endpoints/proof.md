# Proof: endpoint failure of the odd-odd double Fourier tail converse

## Primary
Zoltán Sáfár, Absolutely convergent double Fourier series and generalized multiplicative Lipschitz classes of functions, Acta Sci. Math. (Szeged) 75 (2009), 617–633. Received October 7, 2008; revised January 20, 2009. Primary https://acta.hu/download.phtml?id=3075#page=3 (printed p.619), repository https://acta.bibl.u-szeged.hu/16323/.
Exact original problem after Theorem 2(ii): whether its assertion holds upon replacing both strict positive lower exponent bounds by 0≤alpha,beta<1. (Definitions p.618, inequalities (1),(3),(5),(7),(8),(9).)
Specifically, L(x,y)=L_1(x)L_2(y), each L_i positive nondecreasing on (0,∞), tending to infinity with L_i(2t)/L_i(t)→1. For f(x,y)=sum_{k,l∈Z}a_{k,l} exp(i(kx+ly)), assume absolute summability and real a_{k,l}≥0 on positive quadrant and a_{k,l}=−a_{−k,l}=−a_{k,−l} for nonzero k,l. Assume mixed first difference satisfies
\[
|f(x+h,y+t)-f(x+h,y)-f(x,y+t)+f(x,y)|
\le C \frac{|h|^\alpha |t|^\beta}{L_1(1/|h|)L_2(1/|t|)}.
\]
Does this imply the tail condition (9)
\[
\sum_{|k|\ge M,\,|l|\ge N}|a_{k,l}|
=O\left(\frac{M^{-\alpha}N^{-\beta}}{L_1(M)L_2(N)}\right)
\quad(M,N\in\mathbb N)?
\]
Theorem 2(ii) of the source already gives yes for 0<alpha,beta<1. The endpoint question is also repeated in the author's 2011 English PhD thesis summary, https://doktori.bibl.u-szeged.hu/797/2/angol.pdf#page=10, p.10 after Theorem 4.3.2; its problem sentence mistakenly refers to Theorem 4.2.2(ii) rather than the immediately preceding matching tail converse. We count the original 2009 question and not the repeated thesis statement.

## Theorem
For every pair of positive nondecreasing factors L_1,L_2 satisfying the exact source's condition (3), and any alpha,beta∈[0,1), the implication above holds for all absolutely summable real odd-odd sign-pattern Fourier coefficients if and only if both alpha and beta are strictly positive. In every endpoint case we produce a counterexample for the given prescribed L_1,L_2, with tail ratio unbounded along a set of pairs with M,N→∞. Thus the original question has a fully negative answer. No extra assumptions such as coefficient monotonicity were in the original; no claim about arbitrary nonproduct majorants.

## Proof
The positive interior implication is precisely the source's Theorem 2(ii). For the negative cases construct one-variable functions first.

Let a∈[0,1) and L satisfy the source's factor assumptions. Put w_j=2^{-ja}/L(2^j), j≥0. Then w_j is positive and nonincreasing, w_j→0, and w_{j+1}/w_j→2^{-a}. Choose nonnegative masses m_j≤w_j with sum_j m_j<∞; their specific choice comes later. For k=2^j,...,2^{j+1}−1, set c_k=m_j/2^j. The sine series
\[
g(x)=\sum_{k\ge1}c_k\sin(kx)=\sum_{j\ge0}B_j(x)
\]
converges absolutely and uniformly by construction. Here B_j is its j-th dyadic block.

Write d=dist(x,2πZ)∈[0,π]. If d=0 then all B_j(x)=0. Otherwise, each block satisfies
\[
|B_j(x)|\le C m_j\min(2^j d,(2^j d)^{-1}).
\]
The first bound follows from |sin(kx)|≤kd and k<2^{j+1}; the second follows by writing the complex geometric sum of 2^j consecutive powers e^{ikx} and bounding it by 2/|1−e^{ix}|≤C/d. For every fixed d>0, the sum over all j≥0 of min(2^j d,(2^j d)^{-1}) is at most an absolute constant, by splitting below and above its crossing at 2^j d=1 and summing the geometric series. Since the w_j decrease, it follows that
\[
\sup_x\left|\sum_{j\ge J}B_j(x)\right|\le C w_J.
\]
For j<J, |B_j'(x)|≤2^{j+1}m_j≤2^{j+1}w_j. The successive ratio of 2^j w_j tends to 2^{1-a}>1; therefore for all J
\(\sum_{j<J}2^j w_j\le C_a 2^J w_J\)
with a constant also depending on L. (Choose an eventual ratio >1 and sum a backward geometric series; absorb the finitely many initial terms.) For 2^{-J-1}<|h|≤2^{-J}, split g into blocks below and above J and use the mean-value bound on the former and twice the uniform tail bound on the latter. This gives
\[
\sup_x|g(x+h)-g(x)|\le C w_J\le C'\frac{|h|^a}{L(1/|h|)}.
\]
The final comparison follows by monotonicity and the uniformly bounded dyadic ratio L(2^{J+1})/L(2^J), with |h|^a≥2^{-(J+1)a}. For |h|≥1, the quotient on the right is bounded below by 1/L(1)>0, and the boundedness of g finishes the estimate for all nonzero h.

At dyadic cutoff 2^J the coefficient tail is exactly sum_{j≥J}m_j. If a>0, take m_j=w_j for every j; this is summable because the ratio tends to 2^{-a}<1, and its tail is ≥w_J for every J. If a=0, w_{j+1}/w_j→1. For each integer q≥1 choose J_q successively as large as necessary so that the length-q windows I_q={J_q,...,J_q+q−1} are disjoint, J_q→∞, q w_{J_q}≤2^{-q}, and w_j≥w_{J_q}/2 for j∈I_q. This is possible because w_j→0 and for each fixed q the ratio w_{J+q−1}/w_J→1 as J→∞. Define m_j=w_j on the union of those windows and zero elsewhere. The total masses sum to at most sum_q 2^{-q}, yet
\[
\sum_{j\ge J_q}m_j/w_{J_q}\ge q/2\to\infty .
\]
Thus for every allowed L a zero exponent admits arbitrarily bad tail ratios along a subsequence without violating the required modulus.

Take such constructions with (a,L)=(alpha,L_1) and (beta,L_2), yielding positive-frequency coefficient sequences c_k and d_l and sine functions g_1,g_2. Define f(x,y)=−4g_1(x)g_2(y). Using sin(kx)=(e^{ikx}−e^{-ikx})/(2i), its double Fourier coefficients are a_{k,l}=c_k d_l for k,l≥1, with signs reversed for each individual frequency reversal, and a_{k,l}=0 on the axes. Thus they satisfy precisely (1),(7),(8), and their sum of absolute values is finite. Uniform convergence gives the Fourier expansion exactly. The mixed first difference is −4(g_1(x+h)−g_1(x))(g_2(y+t)−g_2(y)), so the preceding one-dimensional modulus estimates prove membership in the source's Lip(alpha,beta;1/L).

For M=2^J and N=2^K the absolute rectangular tail is
\(4(\sum_{j\ge J}m_j^{(1)})(\sum_{\ell\ge K}m_\ell^{(2)})\).
Divide this by w_J^{(1)}w_K^{(2)}. In a positive exponent coordinate the ratio is at least one for every dyadic cutoff; in a zero exponent coordinate the chosen windows give ratios at least q/2 along J_q→∞. Choose independently the subsequences in the two coordinates (e.g. any growing dyadic indices for a positive coordinate, and the window indices for zero coordinates). If at least one exponent is zero, the product tends to infinity along the resulting M,N→∞. This refutes (9) in every endpoint case for every admissible prescribed product weight.


## Related work and review
The positive-interior theorem is already in Sáfár (2009), p.619. Móricz (2008), DOI10.4064/cm113-1-7, treats the different nonnegative coefficient case at zero and the odd-sign case only for positive exponents. The author's 2011 English PhD thesis summary repeats the question. A separate root OpenAI Dot independently checked the source and proof; no human or Lean review is claimed.
