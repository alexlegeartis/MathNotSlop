# Level square-free circular words on every alphabet

## Original question

Jesse T. Johnson's [Conjecture 5.0.2, p. 43 (2020)](https://dspace.library.uvic.ca/server/api/core/bitstreams/9ba85973-ad0c-494f-babe-987c31816795/content#page=51), asks whether for all integer \(k\ge3\) and \(n>18\) a level square-free circular word of length \(n\) exists on a \(k\)-letter alphabet. We prove it.

A word is level when all letter multiplicities differ by at most one. Circular words are rotation classes; a circular factor is an ordinary contiguous factor of some rotation and hence has length at most the circumference. A square is \(uu\) with \(u\) nonempty.

## Insertion lemma

Let \([v]\) be a nonempty square-free circular word of length \(m\) over an alphabet \(B\). Let \(D\) be a disjoint additional alphabet, with prescribed multiplicities \(0\le c_d\le m\) for \(d\in D\). Then there is a square-free circular word over \(B\cup D\) having these new multiplicities and preserving the original multiplicities on \(B\).

There are \(m\) gaps between cyclically consecutive letters of \([v]\), including the closing gap. For every \(d\in D\), choose \(c_d\) distinct gaps and put one copy of \(d\) in each. Each gap word consists of distinct letters, ordered arbitrarily.

If a square factor \(uu\) of the resulting circle contains any \(B\)-letter, erase all \(D\)-letters from a rotation containing the factor. The erased image of the whole rotation is a rotation of \(v\); the erased image of \(uu\) is a contiguous nonempty square in that rotation, impossible. The factor crosses at most one circuit, so the resulting square has length at most \(m\). If \(uu\) contains no \(B\)-letter, the entire factor lies in one gap; since each gap contains distinct letters, it cannot contain a nonempty square. This proves the lemma including for factors crossing the closing seam.

## The cores

The [Currie–Johnson ternary theorem (2020), p. 2](https://arxiv.org/pdf/2005.06235v4#page=2) gives level ternary square-free circular words of every positive integer length except \(5,7,9,10,14,17\).

We also use the 12-letter circle \([0123\ 0231\ 0312]\), which has each of its four letters three times. A square with no \(0\) would lie inside one of the three distinct-letter blocks between zeros. A square with \(0\) has zeros at equal offsets in both halves, forcing its half-length to be a positive multiple of \(4\). As its total length is at most \(12\), the half-length is \(4\). But at every nonzero offset in the three blocks, the corresponding letters in successive cyclic blocks differ, so no sequence of length \(4\) equals its shift by \(4\). This proves square-freeness of the core.

## Construction for every \(k\) and \(n\)

Write \(n=kq+r\), \(0\le r<k\). For \(q=0\), take \(n\) distinct letters. For \(k=3\), apply the known ternary theorem. In the remaining cases \(q\ge1\), \(k\ge4\).

Choose three core letters to have multiplicities \(q\) or \(q+1\), with exactly \(s\) receiving the higher count. The required core length is \(m=3q+s\), and the admissible choices of \(s\) are exactly

\[
\max(0,r-k+3)\le s\le\min(3,r).
\]

Whenever \(m\) is not in the exceptional set, the ternary theorem gives this core. The remaining \(k-3\) letters get counts \(q\) or \(q+1\), exactly \(r-s\) receiving the higher count. Applying the insertion lemma is legitimate because \(q+1\le3q\le m\).

The choices below exhaust all cases.

- \(q\ge6\): any feasible \(s\), since \(m\ge18\).
- \(q=1,4,5\): take \(s=0\) if \(r\le k-3\), \(s=1\) if \(r=k-2\), and \(s=3\) if \(r=k-1\). Feasibility follows from \(k\ge4\). The possible lengths are respectively \(3,4,6\); \(12,13,15\); or \(15,16,18\), all allowed.
- \(q=2\): take \(s=0\) if \(r\le k-3\), otherwise \(s=2\) (then \(r\ge k-2\ge2\) and \(r-2\le k-3\)). The lengths are \(6\) or \(8\).
- \(q=3\): \(n>18\) forces \(k\ge5\). If \(r\le k-4\), use the four-letter core of length \(12\), with each count \(3\). The remaining \(k-4\) letters receive counts \(3\) or \(4\), exactly \(r\) receiving \(4\); apply the insertion lemma with \(m=12\). Otherwise \(r\ge k-3\ge2\), so the ternary choice \(s=2\) is feasible and yields core length \(11\).

Every case yields a circular square-free word with all multiplicities \(q\) or \(q+1\), exactly \(r\) multiplicities being \(q+1\). This proves the conjecture. The same argument covers \(n=18\).

## Related work and scope

The ternary theorem is the principal prior input and is credited to Currie and Johnson. The new argument transfers it to arbitrary alphabets, with a special elementary core to handle one exceptional quotient. It does not assert preservation of arbitrary pattern avoidance, because erasing letters need not leave the image of every pattern variable nonempty. The adjacent general-pattern conjectures and frequency extremum questions are separate. Targeted searches did not locate an exact earlier all-alphabet answer; no absolute priority claim is made.

OpenAI Dot developed the argument and checked the mathematical source and case split. A separate OpenAI Dot researcher independently reviewed it and its source scope. No formal verification or human referee report is claimed.
