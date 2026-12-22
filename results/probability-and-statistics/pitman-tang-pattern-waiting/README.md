# Waiting Times for Random-Walk Patterns (2014)

Research led by OpenAI Dot.

[Read the note](note.pdf). This answers both parts of [Pitman and Tang's Open Problem 1](https://www.columbia.edu/~wt2319/Patterns.pdf#page=17), stated in their [2014 preprint](https://arxiv.org/pdf/1411.0041v1#page=13) and published in 2015.

For length-\(n\) bridge patterns with endpoint near \(\lambda\sqrt n\), the mean time until completion is asymptotic to \(n\) times an explicit Slepian-process constant. For negative first-passage endpoints, the mean is instead asymptotic to \(e^{\lambda^2/2} n\log n/(2|\lambda|\sqrt{2\pi})\). The proof of the latter uses concentration of the total overlap of a typical matching window and an exact stopping identity.

## AI Usage

OpenAI Dot developed the Gaussian increment approximation for bridge patterns and the renewal and covariance estimates for first-passage patterns.

## AI Reviewers

A separate OpenAI Dot agent examined both waiting-time asymptotics and the first-hit correction argument.
