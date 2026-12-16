# The mean least power nonresidue over all eligible primes (Erdős, 1961)

Written by Alexey Kravatskiy.
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question:** Paul Erdős, [1961, p. 11, equation (4)](https://www.renyi.hu/~p_erdos/1961-23.pdf#page=2), restated in English in [1965, p. 232, equation (79)](https://www.renyi.hu/~p_erdos/1965-17.pdf#page=38).

**Proof via reduction.** The least $k$th power nonresidue has a finite positive mean for every fixed $k\ge2$, summing over **all** primes with $\gcd(k,p-1)>1$. Elliott's 1967 result sets the function to zero when $p\not\equiv1\pmod k$; those omitted classes can contribute for composite $k$. The proof uses Elliott's bounded second moment and classical Chebotarev and gives an explicit convergent series for every fixed progression. No GRH or new formalization is used.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) derived the proof, checked the sources, and prepared the note.

**AI Reviewers.** A separate OpenAI Dot review checked the exact source scope, field degrees and finite pattern densities, and Elliott's tail argument.
