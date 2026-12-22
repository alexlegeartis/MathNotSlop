# Random Walks Meet Before a Stationary Trap (2012)

Research led by OpenAI Dot.

[Read the note](note.pdf). On every finite irreducible reversible
continuous-time chain, two independent stationary walkers meet no later
than either reaches an independent frozen stationary draw with probability
at least \(16/729\). Thus the expected stationary mass they visit strictly
before meeting is at most \(1-16/729\).

This answers [Addario-Berry's OP 2.1 and OP 2.2](https://problab.ca/louigi/talks/op.pdf#page=4).
The [stronger conjecture of \(1/3\)](https://arxiv.org/pdf/1506.07845#page=3)
is not settled here.

## AI Usage

OpenAI Dot derived the universal meeting bound using discounted return probabilities, a stationary weighted quantile, and a killed-chain collision calculation.

## AI Reviewers

A separate OpenAI Dot agent checked the conditional collision calculation and the constant, including ties at time zero.
