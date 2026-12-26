# Proof

Let \(\phi=(1+\sqrt5)/2\), \(\psi=-1/\phi\). For the nonadjacent Fibonacci digits \(e_j\) of \(n\), set \(S(n)=\sum e_jF_{j+1}\). Binet's identity gives \(\lfloor\phi n\rfloor=S(n)-\epsilon(n)\), where \(\epsilon=1\) precisely when the least nonzero Fibonacci digit has even index, and is zero for \(n=0\).

The attached checker defines a fixed 164-state digit table with output \(100A+D\). Its candidate one-position is \((a(n),b(n))=(\lfloor\phi n\rfloor+A,\lfloor\phi n\rfloor+A+n+D)\), or the transpose. Its initial zero-index special case is \((0,1)\).

In a synchronous digit machine, the carry pair \((U,V)\) for \(\sum(c_jF_j+d_jF_{j+1})\) updates as \((V+c_j,U+V+d_j)\), and the final integer is \(U+2V\). The conjugate \(U+V\psi\) is bounded by contraction; the real value \(U+V\phi\) of any viable state is bounded backwards from the finite target value. This provides rigorous finite bounds tested by signed integer-square comparisons; see the mathematical details in the TeX note.

The verifier constructs deterministic automata for known zero positions \(P_0\), candidate one positions \(P_1\) and the existence of an earlier candidate one-value in the same row, column or diagonal. All existentially guessed words fit in the same padded length. The five-machine product checks, for all valid digit words, the identity
\[
P_1(x,y)=\neg P_0(x,y)\wedge
\neg\exists (u,v)\text{ a legal option of }(x,y):P_1(u,v).
\]
This holds at all 40,497 reachable states. Induction on \(x+y\) and the mex definition imply exact agreement with \(G(x,y)=1\). The 2,104-state adjacent-index ordering check ensures \(a(n+1)>a(n)\), and the table's offset bounds and first values ensure \(a\le b\). Every reachability/minimization operation is ordinary finite-language construction. Running `node check.js` reproduces the proof certificate; no numerical sampling hypothesis is used.

The proof is computer-assisted and has been independently replayed, not Lean-formalized or human-refereed.

