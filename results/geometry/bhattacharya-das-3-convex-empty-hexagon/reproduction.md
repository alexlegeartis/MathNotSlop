
# Supplementary reproducibility details

## solution.md

Run `python3 verify.py witness` and `python3 verify.py cnf > n36.cnf`. PicoSAT 965 produces an ASCII RUP refutation with 54,157 lines, including the empty clause. After removing PicoSAT's `%RUPD32` header, DRAT-trim in forward RUP-only mode verified the entire refutation with zero RAT lemmas.

- DIMACS SHA-256: `c24aae1a8a44ee69fac06aec409644e6ae82ed42577126673f170558c777fda9`.

- ASCII RUP SHA-256: `44308eda9c9d5a73361d9c7b1b92e952fccbab7b296679801a99438cadfe4c35`.

- XZ-compressed RUP SHA-256 (Python lzma preset 6): `f7936f77a2a143cc52e74d9f3560c7ede0e07c1bcab022c4d16295987700c0c9`.
