
# Supplementary reproducibility details

## body.tex

\begin{verbatim}
python3 verify_hexagon_optimum.py optimum-manifest.txt
\end{verbatim}


The replay uses the Python standard library only.

With Python 3 and assertions enabled, run:

python3 verify_hexagon_optimum.py optimum-manifest.txt

## solution.md

    python3 verify_hexagon_optimum.py optimum-manifest.txt


There are 486 adjacent dyadic intervals covering \([0,1/2]\). On each, the manifest gives a point \(x_0\) and an invertible rational matrix \(M\), and the independent replay builds a box \(B_0\) about \(x_0\). For every \(t\) in that interval, \(x\mapsto x-M f(t,x)\) maps \(B_0\) strictly into itself and has a prescribed uniform contraction norm less than one: the test uses the interval matrix \(I-MD_x f([t_-,t_+],B_0)\) and a centered mean-value enclosure of \(M f(t,x_0)\). It follows that \(f=0\) has a root in the box for each \(t\); no root obtained by the proposal routine is itself trusted. Every interval operation uses 100 fractional dyadic bits with explicitly directed integer rounding, square-root enclosures using integer square root, and exact inclusions. The replay uses the Python standard library only.

With Python 3 and assertions enabled, run:

    python3 verify_hexagon_optimum.py optimum-manifest.txt
