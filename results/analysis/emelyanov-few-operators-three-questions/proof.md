# Proof

Take Plebanek's ZFC infinite connected compact Hausdorff space $K$ with few operators (Topology Appl. 143 (2004), Theorem 1.3): every bounded real operator on $C(K)$ has the form $M_g+W$, where $g$ is continuous and $W$ weakly compact. The space $K$ has no isolated points.

**Diagonal extraction and positivity.** For any neighborhood of $x$ on which $|g|>|g(x)|-\epsilon$ select mutually disjoint normalized nonnegative continuous bumps $f_j$, each with a point $x_j$ where $f_j(x_j)=1$. They are weakly null by the finite-measure bound, so the Dunford–Pettis property implies $\|Wf_j\|\to0$. Evaluating $(M_g+W)f_j$ at $x_j$ gives $\|g\|\le\|M_g+W\|$. If $T=M_g+W$ is positive, the same test on a neighborhood with $g<0$ is impossible, so $g\ge0$. The norm bound implies uniqueness of $g$; the weakly compact ideal property gives a contractive unital algebra homomorphism $\Gamma(T)=g$.

Also $W$ is positive when $T$ is positive. For fixed $y$, evaluation of a signed Radon measure at $\{y\}$ is a bounded functional $F_y$ on $C(K)^*$. By Gantmacher, $W^{**}F_y\in C(K)$, hence $x\mapsto(W^*\delta_x)(\{y\})$ is continuous. For $x\ne y$ this is a singleton mass of the positive measure $T^*\delta_x$, and by continuity it is nonnegative at $x=y$. The measure $W^*\delta_x$ equals $T^*\delta_x$ outside $\{x\}$ and has nonnegative mass at $\{x\}$, so it is positive.

**Questions 14, 15.** If $T$ is positive and doubly power bounded, write $\Gamma(T)=g\ge0$ and $\Gamma(T^{-1})=h$. From $gh=1$ and boundedness of all integer powers, $g=h=1$. Then $T=I+W$ with $W\ge0$. For every $n\ge1$ we have $T^n\ge I+nW$. For $f\ge0$, $n\|Wf\|\le\|T^nf\|\le C\|f\|$, forcing $W=0$ and $T=I$. Thus this same infinite space refutes both proposed universal existence assertions.

**Question 1.** If $T$ is positive power bounded and mean ergodic, the extraction gives $0\le g\le1$. Pass to the complexification. For $|\lambda|=1$, $\lambda\ne1$, factor $T-\lambda I=M_{g-\lambda}(I+V)$ with $V=M_{1/(g-\lambda)}W$ weakly compact. The composition $V^2$ is compact by Dunford–Pettis and Eberlein–Šmulian. Each $I+tV$ is Fredholm because $I-tV$ is a two-sided parametrix modulo compact operators, and its index is zero by homotopy. Thus $I-\lambda^{-1}T$ is Fredholm of index zero. With $B=\lambda^{-1}T$, bounded powers imply $\ker(I-B)\cap\operatorname{ran}(I-B)=\{0\}$, since $x=(I-B)y=Bx$ implies $nx=y-B^ny$. Index zero gives a direct sum of the kernel and closed range. Cesàro averages converge uniformly on the range to zero by telescoping and the bounded inverse of $(I-B)$ restricted to the range, and equal the identity on the kernel. Every nontrivial unit-circle twist is thus uniformly mean ergodic.

The roots-of-unity identity $A_n(T^m)=\sum_{\omega^m=1}A_{mn}(\omega T)$ now proves mean ergodicity of every power whenever $T$ is mean ergodic. This is the negative answer to Question 1.

See the note for exact source locators, the classical few-operator construction and distinctions from adjacent known examples.

