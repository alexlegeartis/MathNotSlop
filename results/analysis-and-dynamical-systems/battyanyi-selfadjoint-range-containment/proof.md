# Proof outline

Let \(A=U+iV\), with \(U,V\) self-adjoint. If every self-adjoint \(S\) is in the image of \(T\mapsto TA-AT^*\), representing \(I\) gives \(i(TV-VT^*)=I\). Thus \(V\) is bounded below and invertible.

Set \(C=V^{-1}U\). Writing \(TV=D-iS/2\) with \(D=D^*\), the vanishing skew-adjoint component yields \(DC-C^*D=i(SC+C^*S)/2\). Since \(C^*V=VC\), left multiplication by \(V^{-1}\) and complexification show that \(EC+CE\) lies in the range of the derivation \(\delta_C(B)=BC-CB\) for every bounded \(E\). Adding \(\delta_C(E)\) gives \(EC\in\operatorname{ran}\delta_C\).

The open mapping theorem on the closed relation \(\delta_C(B)=EC\) gives a bounded lifting constant \(K\), and trace duality gives \(\|CY\|_1\le K\|CY-YC\|_1\) for all trace-class \(Y\). Test \(Y=\sum_{k=0}^{n-1}C^k XC^{n-1-k}\) for rank-one \(X\) of trace norm one. Telescoping and cyclicity imply \(n|\operatorname{tr}(XC^n)|\le2K\|C^n\|\). Optimizing \(X\) forces \(n\le2K\) whenever \(C^n\ne0\), so \(C\) is nilpotent. If its index is \(m\ge2\), take \(X=x\otimes f\) with \(C^{m-1}x\ne0\) and \(fC^{m-1}\ne0\). The same sum with \(n=m\) commutes with \(C\), but its product by \(C\) is nonzero by linear independence of \(Cx,\ldots,C^{m-1}x\). Contradiction.

Hence \(C=U=0\), so \(A=iV\) is invertible skew-adjoint. Conversely, as Battyányi already proved, such an \(A\) gives exactly the self-adjoint operators. Strict containment is impossible.

The result concerns actual ranges, not their norm closures, and is distinct from the p. 662 weighted-shift question.
