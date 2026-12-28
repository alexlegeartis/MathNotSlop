# More anti-tau numbers than tau numbers (2002)

Alexey Kravatskiy

## The question

Write $d(m)$ for the number of positive divisors of the positive integer $m$. Call $m$ a tau number if $d(m)\mid m$, and an anti-tau number if $\gcd(m,d(m))=1$. Let $T(n)$ and $AT(n)$ count the respective types among $1,\ldots,n$. Zelinsky [Zelinsky (2002), Conjecture 56, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.pdf#page=15) asked whether $T(n)<AT(n)$ for every integer $n>3$. His Theorem 58 establishes the inequality for all sufficiently large $n$.

For every integer $n>3$, $T(n)<AT(n)$.

## Proof

We use the elementary structural facts in Zelinsky's Theorems 2--3 and 55(d) [Zelinsky (2002)](https://cs.uwaterloo.ca/journals/JIS/VOL5/Zelinsky/zelinsky9.html). An odd tau number is a square because $d(m)$ is odd if and only if $m$ is a square. If $m=2u$ with $u$ odd, then $d(m)=2d(u)$, so $m$ is a tau number exactly when $u$ is. All other tau numbers are multiples of four. Thus $$T(n)\le\frac n4+\frac{\sqrt n+1}{2}+\frac{\sqrt{n/2}+1}{2}
\le\frac n4+\sqrt n+1.$$ The three terms bound the counts of multiples of four, odd squares, and twice odd squares.

Every odd squarefree integer is an anti-tau number because its divisor count is a power of two. An odd integer up to $n$ that is not squarefree is divisible by an odd square $q^2$, for some odd integer $3\le q\le\sqrt n$. There are at most $n/(2q^2)+1/2$ odd multiples of $q^2$ up to $n$. Using $$\sum_{j\ge1}\frac{1}{(2j+1)^2}\le
\sum_{j\ge1}\frac{1}{4j(j+1)}=\frac14$$ and the fact that there are at most $\sqrt n/2$ odd integers $q$ in this range, a union bound gives $$AT(n)\ge\frac n2-\frac n8-\frac{\sqrt n}{4}
=\frac{3n}{8}-\frac{\sqrt n}{4}.$$ Consequently $$AT(n)-T(n)\ge\frac n8-\frac{5\sqrt n}{4}-1>0
\qquad(n\ge121).$$ The last expression is positive at $\sqrt n=11$ and increases thereafter.

It remains to check $4\le n\le120$. By the initial classification, the only possible tau numbers in this range lie among multiples of four, odd squares, and twice odd squares. Applying $d(\prod p^e)=\prod(e+1)$ to these candidates gives precisely the following 18 tau numbers up to 120: $$\begin{gathered}
1,2,8,9,12,18,24,36,40,56,60,72,80,84,88,96,104,108.
\end{gathered}$$ By the same divisor formula, each number in the following list of 19 is anti-tau: $$1,3,4,5,7,11,13,15,16,17,19,21,23,25,27,29,31,33,35.$$ Hence strict inequality holds for $35\le n\le120$. For $4\le n\le34$ it suffices to check $n=4$ and the points where $T$ increases, namely $8,9,12,18,24$, since $AT$ is nondecreasing: $$\begin{array}{c|rrrrrr}
n&4&8&9&12&18&24\\
\hline
T(n)&2&3&4&5&6&7\\
AT(n)\text{ (lower bound)}&3&5&5&6&10&13
\end{array}$$ Every inequality is strict, completing the proof.

## Scope

The asymptotic comparison and the elementary structural facts used here are due to Zelinsky. The contribution is a direct all-$n$ proof of his Conjecture 56, with an explicit threshold and short finite verification. No other refactorable-number conjecture is claimed.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the mathematical proof, original source, and related literature. No human or Lean verification of this note is claimed.
