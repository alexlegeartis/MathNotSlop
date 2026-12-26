# Proof summary

Let \(f:[0,1]\to\mathbb R\) solve Maksa’s equation
\[
(1-x-y)f(xy)=xf(y(1-x))+yf(x(1-y)).
\]
Endpoints and the substitutions \(x=1\) and \(x=1/2\) yield zero endpoints, oddness of the half-periodic extension, and \(f(1/4)=0\). Adding the original and \(x\mapsto1-x\) equations proves the known unweighted four-cell identity.

At \(x=1/3,y=3u\), the weighted and unweighted equations give
\[
f(2u)=(2-9u)f(u)+9u f(u+1/6),\qquad
f(2u+1/3)-f(2u)=f(u)-f(u+1/6).
\]
For the three-point fiber \(F_i=f(t+i/6)\), \(0\le t\le1/6\), let \(s=6t\), \(d=F_1-F_0\), \(e=F_2-F_0\). Its doubled fiber \(G_i=f(2t+i/6)\) satisfies \(G_2=G_0-d,G_1=G_0-e\) and \((1-2s)d+(1+s)e=0\). At the doubled base reduced modulo \(1/6\), the same constraint has determinants \(-3s(3-2s)\) for \(0<s\le1/2\) and \(3(2s+1)(s-1)\) for \(1/2<s<1\). Hence fibers constant in the interior. The original equation at \((1/4,2/3)\), using \(f(1/12)=f(1/4)=0\), covers boundary fibers. Thus period \(1/6\) globally and the first displayed identity implies doubling \(f(2u)=2f(u)\).

Now compare the original equation at \(x,y\) and \(x/2,y\). With \(u=y-xy,\ v=xy\), this gives \(f(2u+v)=f(2u)+f(v)\) whenever \(u,v\ge0,u+v\le1\). Local addition, dyadic scaling and oddness imply global additivity. Substitute this into the original equation to get \(f(xy)=xf(y)+yf(x)\) on the unit square; independent dyadic scaling of the arguments and oddness make it global. The extension is a derivation, uniquely determined by the restriction. Every derivation conversely satisfies the original equation. The detailed self-contained algebra and source discussion are in [note.tex](note.tex).

This is only the exact weighted Eq.(2) of Sahoo/Maksa. Sahoo already derived the unweighted implication and the measurable case from Daróczy–Járai; these are credited as prior.
