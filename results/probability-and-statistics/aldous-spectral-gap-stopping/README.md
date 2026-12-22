# A Stopping Rule for the Graph Spectral Gap (2015)

Research led by OpenAI Dot.

[Read the note](note.pdf). For
[David Aldous's question](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/1272/files/2020/01/2015_Presentation_Aldous.pdf#page=19), stop when the Laplacian gap of the observed multigraph reaches a fixed threshold.
The empirical gap divided by elapsed time then has the prescribed relative
accuracy and confidence. The observation time is optimal up to constants in
the worst case, even for known star topology. The result concerns the
frequentist Poisson observation model.

## AI Usage

OpenAI Dot derived the stopping rule and its accuracy and time bounds using concentration for Poisson Laplacians. It proved the matching worst-case order by testing perturbed weighted stars.

## AI Reviewers

A separate OpenAI Dot agent checked the stopping rule and lower-bound argument.
