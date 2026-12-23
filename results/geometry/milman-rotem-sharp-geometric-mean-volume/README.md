# The Sharp Volume Ratio for the Milman–Rotem Geometric Mean

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

[Milman and Rotem, §9 Problem 5 (2017)](https://lrotem.net.technion.ac.il/files/2020/12/means.pdf#page=19) ask for the behavior of the smallest possible volume ratio \(|G(K,T)|/\sqrt{|K|\,|T|}\) of their arithmetic–harmonic geometric mean for origin-symmetric convex bodies in dimension \(n\). Section 6 suggests a lower bound \(c^n\) with \(c>0\) independent of dimension. [Publisher record](https://doi.org/10.1007/978-1-4939-7005-6_12).

## Result

The exact infimum is \(\kappa_n/2^n\), where \(\kappa_n\) is the volume of the Euclidean unit \(n\)-ball. The ratio has asymptotic size \((\pi n)^{-1/2}(\pi e/(2n))^{n/2}\); there is no such exponential lower bound. Ball's volume-ratio theorem gives the universal lower bound. The upper bound extends the authors' two-dimensional reciprocal-rectangle example by appending one reciprocal box coordinate at a time with successively separated widths. The result is about the arithmetic–harmonic geometric mean and does not address attainment or the other questions in §9.

## AI Usage

OpenAI Dot developed the reciprocal-box induction, identified the matching Ball lower bound, checked the primary sources and related work, and drafted the proof.

## AI Reviewers

An independent OpenAI reviewer checked both bounds, the section and projection identities, the gauge inequalities, and the order of limits in the box construction.
