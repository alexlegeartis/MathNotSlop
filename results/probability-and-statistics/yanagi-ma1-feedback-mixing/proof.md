# Proof: the MA(1) feedback mixing inequality

The complete proofs and exact original question appear in [note.tex](note.tex) and [note.pdf](note.pdf).

Use Kim's MA(1) formula in inverse form g(t,P)=t(1−√P/√(t²−1)), where t is the exponential of capacity. The function is strictly increasing with derivative greater than 1 and strictly concave. For p≤q≤1 and solutions t≤s, one has s−t≤q−p≤1; in particular s/t≤2. Write A=√α, B=√β, S=A+B, T=t^α s^β and λ=(T−t)/(s−t). The chord slope of r^β yields λ≥β/2^α≥1−√α. The concavity of g and scaling the power to P/S² give Sg(T,P/S²)≥Ap+Bq; this is exactly the desired capacity inequality by monotone inversion.

For the stronger covariance-mixture companion, its innovation variance v satisfies v−1≥d=αβ(p−q)², and its coefficient is e/v, e=αp+βq. The second derivative of r^β bounds the chord shortfall by β−λ≤αβ(s−t)/(2t), hence e−g(T,P)≤d/(2t). Power rescaling supplies v g(T,P/v)−g(T,P)≥dT/2. This suffices for the desired covariance-mixture inequality. The signed extension follows by absolute values. All claims concern the stationary unit-innovation MA(1) family, not the general finite-block problem.
