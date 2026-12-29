# Positive-Matrix Counterexamples to Hadamard Minimization

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question and conclusion

Romeo–Tilli, [*On some variational problems in the theory of unitarily invariant norms and Hadamard products*](https://doi.org/10.1016/S0024-3795(00)00284-6), Linear Algebra and its Applications 326 (2001), 161–172, Theorem 4.1, p. 171, proves
$$
\min_{Q\ \mathrm{unitary}}\|Q\circ G\|_*=
\min_{P\ \mathrm{permutation}}\|P\circ G\|_*
$$
when $G=\Lambda A\Delta$, where $A$ is entrywise nonnegative and $\Lambda,\Delta$ diagonal unitary. Remark 4.2 asks whether the statement extends to every Ky Fan norm and whether it holds over all invertible $W$ with the normalization $\|W^{-1}\|_{\mathrm{op}}$.

We refute both extensions, taking $\Lambda=\Delta=I$ and $G$ real entrywise strictly positive. Write $\|\cdot\|_{(k)}$ for the sum of the $k$ largest singular values, $\|\cdot\|_{\mathrm{op}}=\|\cdot\|_{(1)}$, and $\|\cdot\|_*=\|\cdot\|_{(n)}$. If $P=P_\sigma$ is a permutation matrix, the singular values of $P\circ G$ are the absolute values $|G_{i,\sigma(i)}|$, in some order.

## First extension: spectral norm

Let
$$
Q=\frac1{125}\begin{pmatrix}
44&108&-45\\108&-19&60\\-45&60&100
\end{pmatrix},\qquad
G_0=\begin{pmatrix}1&1&0\\1&2&0\\0&0&0\end{pmatrix}.
$$
The integer rows in $125Q$ are orthogonal with squared norms $125^2$. Thus $Q$ is orthogonal. Every permutation selects an entry in the leading $2\times2$ block of $G_0$ (two rows cannot use the same remaining column), and that entry is at least $1$. The permutation $(1,3,2)$ attains $1$.

The product $Q\circ G_0$ vanishes outside its leading block $M/125$, where $M=\begin{pmatrix}44&108\\108&-38\end{pmatrix}$. The leading minors of $120I_2-M$ and $120I_2+M$ are $76$ and $164$. Their determinants are $344$ and $1784$, respectively, so both matrices are positive definite. Hence every eigenvalue of $M$ is strictly between $-120$ and $120$, giving
$$
\|Q\circ G_0\|_{\mathrm{op}}<24/25.
$$
With $J_r$ the $r\times r$ all-ones matrix, set $G=G_0+J_3/100$. This is strictly positive and satisfies
$$
\|Q\circ G\|_{\mathrm{op}}<24/25+1/100=97/100,
\qquad
\min_P\|P\circ G\|_{\mathrm{op}}\ge101/100.
$$
The added term on the left has norm $\|Q\|_{\mathrm{op}}/100=1/100$. This refutes the proposed extension to every Ky Fan norm using order $1$.

## Second extension: trace norm, unbounded normalized ratio

Let $k\ge2$ be even, $n=4^k$. Define
$$
H_4=J_4-2I_4,\qquad H=H_4^{\otimes k},\qquad
W=(H+2J_n)/\sqrt n,\qquad G_{ij}=3/(2+H_{ij}).
$$
Tensoring $H_4^2=4I_4$ and $H_4\mathbf1=2\mathbf1$ gives $H^2=nI_n$, $H\mathbf1=\sqrt n\mathbf1$. The entries of $H$ are ±1 and the diagonal is +1 because $k$ is even. The matrices $W,G$ are strictly positive; $G$ has entries 1 or 3 and diagonal 1.

On the all-ones line, $W$ has eigenvalue $1+2\sqrt n$. On its orthogonal complement, $J_n=0$ and $H/\sqrt n$ is symmetric orthogonal, so the remaining eigenvalues are ±1. In particular $W$ is invertible and $\|W^{-1}\|_{\mathrm{op}}=1$.

By the choice of reciprocal weights,
$$
W\circ G=3J_n/\sqrt n,\qquad
\|W^{-1}\|_{\mathrm{op}}\|W\circ G\|_*=3\sqrt n.
$$
Every permutation selects $n$ entries of $G$ at least 1, and the identity selects all ones. Thus
$$
\min_P\|P\circ G\|_*=n>3\sqrt n\quad(n\ge16).
$$
The ratio $n/(3\sqrt n)=\sqrt n/3$ is unbounded. This directly refutes extension of the valid unitary trace-norm theorem to all invertible matrices, with the original prescribed normalization.

## Earlier work and scope

Tilli's [2001 chapter](https://doi.org/10.1090/conm/281/04665) (Contemporary Mathematics 281, 319–324) established an obstruction for general signed matrices. Romeo–Tilli 2001, Section 2, equations (10)–(12), p. 164 explicitly recalls the signed rank-one Hadamard flattening construction, credited to Tilli. The positive shift $H+2J_n$, preserving the lower singular-value bound, and reciprocal positive weighting are the additional steps used here. The exact chapter was not available; the attribution is based on the authors' direct recap and the chapter abstract. [Zhang–Li, arXiv:2609.25552v1](https://arxiv.org/abs/2609.25552v1) concerns a distinct Frobenius two-factor comparison and separate bounded-rank questions.

The primary p. 171 was verified in the [journal-layout article reproduced by the author](https://www.academia.edu/8204187/On_some_variational_problems_in_the_theory_of_unitarily_invariant_norms_and_Hadamard_products). The publisher binary was inaccessible. Both clauses of this one remark are answered, without changing its original nonnegative unitary trace-norm theorem or asserting results on all individual Ky Fan indices or eigenvalue-difference matrices.

## AI Usage

OpenAI Dot developed the proofs, source and literature checks and manuscript.

## AI Reviewers

An independent OpenAI Dot researcher reviewed both exact counterexamples, including the regular Hadamard dimension family, source statement and related literature, and confirmed the signed rank-one precursor credited above.
