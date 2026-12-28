# A bijection between pattern-avoiding alternating sign matrices and circular permutations (2006)

Alexey Kravatskiy

## The question
An alternating sign matrix (ASM) of order $n$ is an $n\times n$ matrix with entries $0,1,-1$, each row and column summing to one and nonzero entries alternating in sign. A permutation pattern $\pi$ occurs if some increasing row and column indices specify a submatrix with a $1$ at every position prescribed by $\pi$ (other entries are unrestricted). Let $A_n$ denote the ASMs avoiding both $132$ and $123$.

A circular permutation is a permutation modulo cyclic rotation, represented uniquely by the word ending with its largest letter. Let $C_N$ denote the circular permutations of $[N]=\{1,\ldots,N\}$ avoiding $1324$, that is, having no four entries in cyclic order of that relative order.

Johansson's December 2006 thesis [Johansson (2006)](https://liu.diva-portal.org/smash/get/diva2%3A22841/FULLTEXT01.pdf#page=44) (Section 5.5, p. 30) asks: "Open problem: Construct a bijection between 132-123-avoiding alternating sign matrices of order n and 1324-avoiding circular permutations on [n+1]." Johansson and Linusson [Johansson–Linusson (2007)](https://doi.org/10.1007/s00026-007-0330-1) and Callan [Callan (2002)](https://arxiv.org/abs/math/0210014) had established the corresponding enumerations. We give an explicit recursive bijection $\Phi_n:A_n\longrightarrow C_{n+1}$ for every $n\ge1$.

## Decomposing the matrices
Use the structure lemma and its specialization in [Johansson–Linusson (2007)](https://doi.org/10.1007/s00026-007-0330-1), Lemma 3.1 and Theorem 5.1. Let $k$ be the row of the unique $1$ in the rightmost column. (Every nonzero entry of that column is $+1$, as it ends its row.) The decomposition is as follows.

For $k=1$, delete the first row and last column, giving an arbitrary element of $A_{n-1}$. For $k=n$, the matrix is the unique decreasing permutation matrix. For $2\le k<n$, the upper-right block $M_2$ in rows $1,\ldots,k-1$ and columns $n-k+1,\ldots,n-1$ is the decreasing permutation matrix of order $k-1$: avoidance of $123$ forces $M_2$ to avoid $12$. There are two reversible types.

Type I: row $k$ contains only the rightmost $1$; the lower-left block $M_1$ in rows $k+1,\ldots,n$ and columns $1,\ldots,n-k$ is arbitrary in $A_{n-k}$. All unspecified entries are zero.

Type II: row $k$ contains a $-1$ in column $n-k+1$ and a $1$ in column $n$. The lower-left square in rows $k,\ldots,n$ and columns $1,\ldots,n-k+1$, with that $-1$ replaced by zero, is an arbitrary $M_1\in A_{n-k+1}$ whose upper-right corner is zero. All unspecified entries are zero.

For $k\ge2$, combine these types into one reversible copy of $A_{n-k+1}$. In Type I adjoin a first row and last column to $M_1$ containing just a corner $1$, producing $B\in A_{n-k+1}$. In Type II set $B=M_1$. The corner of $B$ is $1$ in Type I and $0$ in Type II. Each possible $B$ is covered, since a corner $1$ permits deletion of its row and column. At $k=n$, use $B=[1]\in A_1$ for the decreasing matrix.

## Decomposing the circular permutations
The structure underlying Callan's enumeration [Callan (2002), Theorem 1](https://arxiv.org/pdf/math/0210014v1#page=2) has a reversible description. For $N\ge3$, fix the largest letter $N$ at the end, and let $t$ be the position of $N-1$. If $t=N-1$, delete $N$ to obtain an arbitrary element of $C_{N-1}$. Insertion after $N-1$ is the inverse: an occurrence using both top letters is impossible because the two largest letters of $1324$ are not cyclically adjacent, and an occurrence using only $N$ can replace it by its adjacent $N-1$.

For $t\le N-2$, the first $t$ letters must be precisely the consecutive block $N-t,\ldots,N-1$ in increasing order. Indeed, an earlier letter $a$ smaller than a letter $b$ between $N-1$ and $N$ would give the pattern $a,(N-1),b,N$. A decreasing pair $x>y$ among the first $t$ letters would give the cyclic pattern $z,x,y,N$, for any lower letter $z$ after $N-1$.

Deleting this prefix and replacing the last letter by $N-t$ gives an element of $C_{N-t}$. Conversely, insert the prefix and increase the final letter to $N$. The largest letter and prefix form a cyclic block of high letters. An occurrence involving at most one high letter would survive in the smaller permutation. With two high letters they must be cyclically adjacent, which is impossible for the largest two entries of $1324$. With three high letters, reading from the single low letter gives the high letters in increasing order or an order beginning with the greatest; neither has relative order $213$, as required. With four high letters the induced circular order is increasing. Thus insertion cannot create a forbidden occurrence.

## The bijection
Set $\Phi_1([1])=12$. For $n\ge2$, let $k$ be as above. If $k=1$, apply $\Phi_{n-1}$ to the smaller matrix $B$ and insert the largest letter $n+1$ immediately after $n$. Otherwise, write the image of the combined smaller matrix as $\Phi_{n-k+1}(B)=v(n-k+2)$ and define
$$\Phi_n(A)=(n-k+2)(n-k+3)\cdots n\,v(n+1).$$
Here $v$ contains exactly the letters $1,\ldots,n-k+1$. This is the non-adjacent circular branch with $N=n+1$ and $t=k-1$.

The inverse reads the position $t$ of $n$ in the word ending with $n+1$. If $t=n$, delete $n+1$, invert recursively, and reinsert the first row and last column containing the corner $1$. Otherwise set $k=t+1$, remove the initial $t$ letters, replace the final letter by $n+1-t$, and invert recursively to $B$. Its upper-right entry determines Type I or Type II, and the matrix decomposition uniquely recovers $A$. For $k=n$, the inverse uses the unique decreasing matrix.

Each recursion decreases $n$. The cases are exhaustive, the structural maps are reversible, and the two constructions are inverse. This proves the bijection.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently checked the mathematical argument, indexed original statement and related literature. No human or Lean verification is claimed.


## Related Work

The structural decompositions and equal enumeration are credited to [Johansson–Linusson (2007)](https://doi.org/10.1007/s00026-007-0330-1) and [Callan (2002)](https://arxiv.org/abs/math/0210014). The new step is the explicit invertible matching of the branches, rather than another enumeration. The original thesis question is verified in the official indexed thesis text; its full binary was inaccessible.
