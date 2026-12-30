# Increasing convex order fails in three-station polling (2015–2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

Three identical stations with explicitly specified bounded continuous preparation and service times give a stationary stop-loss reversal: dynamic earliest-completion routing has a strictly larger expected value of $(W-1)^+$ than cyclic routing, despite the established opposite comparison of ordinary mean waiting times.

Original question: Dorsman, [2015 thesis, §11.3.1, p. 207](https://staff.fnwi.uva.nl/j.l.dorsman/Downloads/thesis.pdf#page=217) and Dorsman–Perel–Vlasiou, [2016 article, §5.1, p. 175](https://ir.cwi.nl/pub/25116/server_waiting_times_in_infinite_supply_polling_systems_with_preparation_times.pdf#page=23). These correct the printed sign of the [2013 report](https://www.eurandom.tue.nl/reports/2013/018-report.pdf#page=18). The distinct two-station question is not addressed.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the counterexample, found the finite-state stationary laws, derived the perturbation bound, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, all transition and balance equations, the stationary coupling and perturbation argument, and relevant prior work. No Lean formalization or human peer review is claimed.
