
# Supplementary reproducibility details

## body.tex

The center archive contains its own
\texttt{replay.py}. For the endpoints, extract the archive and use
\texttt{python3\ verify.py} to check the logs and prime certificates;
use \texttt{sh\ replay.sh} for fresh enumeration. The enumeration uses
C++17 with 128-bit integers and the GMP development library. The


exact bounds on \(j,b,r\). The C++ program covers each \(\ell\), with

\texttt{replay.py}. For the endpoints, extract the archive and use

\texttt{python3\ verify.py} to check the logs and prime certificates;

use \texttt{sh\ replay.sh} for fresh enumeration. The enumeration uses

C++17 with 128-bit integers and the GMP development library. The

## solution.md

The center archive contains its own `replay.py`. For the endpoints, extract the archive and use `python3 verify.py` to check the logs and prime certificates; use `sh replay.sh` for fresh enumeration. The enumeration uses C++17 with 128-bit integers and the GMP development library. The 

Then \(2\le h\le\lfloor(H-s)^{1/e}\rfloor\), and this determines exact bounds on \(j,b,r\). The C++ program covers each \(\ell\), with the first odd \(r\) in shard \(i\) equal to \(2i-1\) and step 128.

The companion archives contain the exact source, per-shard logs and supporting certificates. The center archive contains its own `replay.py`. For the endpoints, extract the archive and use `python3 verify.py` to check the logs and prime certificates; use `sh replay.sh` for fresh enumeration. The enumeration uses C++17 with 128-bit integers and the GMP development library. The mathematical reduction to the stated caps and the fresh enumeration are needed for completeness; verifying only the finite list of prime witnesses would not show that no candidate was missed.
