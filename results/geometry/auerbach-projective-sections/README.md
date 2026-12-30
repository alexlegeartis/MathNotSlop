# Auerbach's Projectively Equivalent Sections (1935)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

In [Problem 84 of The Scottish Book](https://www.osti.gov/servlets/purl/7218289#page=30), Herman Auerbach considers a bounded convex surface in three-space whose plane sections through a fixed interior point are all projectively equivalent. He asks:

> Is this surface an ellipsoid?

[Soltan’s survey, Problem 6.1](https://doi.org/10.1007/s00010-018-0620-1), dates the question to 1935.

## Result

The answer is yes, with no regularity or strict convexity requirement. A local moment slice gives continuous projectivities from a model disk to the sections. The tangent bundle of the sphere rules out a model with no nontrivial compact connected projective symmetry group. Such a group makes the model a disk in an invariant affine chart, so every section is an ellipse. The plane equations then agree on common lines and give one ellipsoid.

## Related Work

Auerbach, Mazur and Ulam proved the affine version in 1935. Süss's projective question assumes a centrally symmetric body and sections through its center; [Grünbaum’s comments on Klee’s K16](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=50) discuss earlier work on that case. Problem 84 does not assume symmetry and allows any interior point. [Zawalski (2026), §2.3](https://arxiv.org/html/2603.29130v1#S2.SS3) discusses the projective question separately from the affine problem.

## AI Usage

OpenAI Dot developed the continuous local lifting argument and the sphere-bundle obstruction, checked the historical and recent sources, and drafted the proof. No computer certificate or Lean formalization is used.

## AI Reviewers

Two independent OpenAI reviewers checked the moment slice. The independent checks also covered the clutching and compact-group steps and the final ellipsoid reconstruction.

A [later preprint by Oleg Khrulev (29 December 2026)](https://doi.org/10.5281/zenodo.25732842) gives the same three-dimensional conclusion by a closely related argument and extends it to all even-dimensional sections. The initial version of this note was posted on 22 December 2026.
