# A six-by-six Fibonacci-like magic square (2012)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract

There exists a six-by-six magic square with 36 distinct positive entries, each the sum of at most two Fibonacci numbers. An explicit square with common line sum 210 and a complete Fibonacci-index certificate establish existence, resolving the order-six case left open by Bacon, Cook and Hendel in 2012 and posed again by Cook in 2016.

## Original question

Bacon, Cook and Hendel, [Extending Freitag's Fibonacci-like magic square to other dimensions (2012)](https://www.fq.math.ca/Papers1/50-2/BaconCookHendel.pdf#page=8), Definitions 1.5–1.6 and concluding discussion p. 126, leave order six unresolved. Cook repeated the existence question at the June–July 2016 conference, recorded in [Problem Proposals, Problem 2, p. 214 (2017)](https://www.fq.math.ca/Papers1/55-5/Problems.pdf#page=2). Each entry must be a distinct whole number expressible as a sum of at most two Fibonacci numbers, and all rows, columns and both principal diagonals must have the same sum. The common sum need not be Fibonacci.

## Construction

Let $F_0=0,F_1=1,F_{i+2}=F_{i+1}+F_i$. The square is

| | | | | | |
|---:|---:|---:|---:|---:|---:|
|58|60|36|14|39|3|
|15|13|7|26|92|57|
|10|5|97|1|8|89|
|94|21|35|2|42|16|
|9|55|29|76|18|23|
|24|56|6|91|11|22|

Every row and column sums to 210. The two diagonal sums are 58+13+97+2+18+22=210 and 3+92+1+35+55+24=210. The increasing list of 36 positive entries is

1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 23, 24, 26, 29, 35, 36, 39, 42, 55, 56, 57, 58, 60, 76, 89, 91, 92, 94, 97.

To verify the representation condition, the corresponding Fibonacci-index array is:

| | | | | | |
|---:|---:|---:|---:|---:|---:|
|(10,4)|(10,5)|(9,3)|(7,2)|(9,5)|4|
|(7,3)|7|(5,3)|(8,5)|(11,4)|(10,3)|
|(6,3)|5|(11,6)|2|6|11|
|(11,5)|8|(9,2)|3|(9,6)|(7,4)|
|(6,2)|10|(8,6)|(10,8)|(7,5)|(8,3)|
|(8,4)|(10,2)|(5,2)|(11,3)|(6,4)|(8,2)|

A singleton i denotes $F_i$, and (i,j) denotes $F_i+F_j$. Using $(F_2,\ldots,F_{11})=(1,2,3,5,8,13,21,34,55,89)$, each expression evaluates exactly to the corresponding numerical entry. All pairs have nonconsecutive indices. This proves existence.

The earlier construction via orthogonal diagonal Latin squares cannot cover order six, but this explicit witness does not require those squares. The result is a single square, not a claim about minimum constant or index-shift families.

## AI Usage

OpenAI Dot found the explicit square and prepared the exact mathematical certificate and exposition.

## AI Reviewers

A separate OpenAI Dot agent independently verified the original question, all arithmetic and Fibonacci representations, and checked related literature.

## References

- M. R. Bacon, C. K. Cook and R. J. Hendel, [Extending Freitag's Fibonacci-like magic square to other dimensions](https://doi.org/10.1080/00150517.2012.12428005), Fibonacci Quarterly 50(2), 119–128 (2012).
- C. Kimberling, compiler, [Problem Proposals](https://doi.org/10.1080/00150517.2017.12427751), Fibonacci Quarterly 55(5), 213–221 (2017), Problem 2.
- H. T. Freitag, [A magic square involving Fibonacci numbers](https://www.fq.math.ca/Scanned/6-1/freitag.pdf), Fibonacci Quarterly 6(1), 77–80 (1968).
