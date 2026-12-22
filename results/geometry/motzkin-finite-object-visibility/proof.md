# The question

Points $p,q$ in a planar set $E$ see each other if $[p,q]\subset E$. For a fixed convex target $K$, an observer sees a translate of $K$ in $E$ if the translate is contained in $E$ and the observer sees at least one of its points. Different observers may see different points of the same translate.

In E2 of *Unsolved Problems in Geometry*, Croft, Falconer, and Guy ask whether a common placement for each three observers guarantees one placement that works for everyone (Croft, Falconer, and Guy 1991, 134). They attribute the question to Motzkin through p. 86 of Valentine’s *Convex Sets* (Valentine 1964). We use the directly verified 1991 formulation, which does not assume simple connectivity. The target below may be made as small as desired relative to the host diameter.



**Theorem 1**. *For each integer $N\ge3$, there is a compact connected planar set in which any $N$ observers can see a common translate of the closed unit disk, but some $N+1$ observers cannot. In fact the host can be a circular annulus, and $N+1$ is the minimum size of an obstructing observer set.*



# The annulus

For $m\ge3$ put $c_m=\cos(\pi/m)$. Choose the inner radius $a$ and outer radius $R$ with $$\frac{1-c_{N+1}}{1+c_{N+1}}
  <a<
  \frac{1-c_N}{1+c_N},\qquad R>a+2.$$ The interval is nonempty since $c_{N+1}>c_N$. Set $E=\{x\in\mathbb R^2:a\le |x|\le R\}$.

An observer $p\in E$ of direction $u=p/|p|$ can see every $q\in E$ with $u\cdot q\ge a$. The segment lies in the outer disk by convexity, and the half-plane $u\cdot x\ge a$ prevents it from crossing the hole. For an inner-boundary observer $p=au$, this condition is also necessary: if the chord remains outside the open hole, the derivative of $|p+t(q-p)|^2$ at $t=0$ from the right must be nonnegative, giving $u\cdot q\ge a$.

For any $N$ observer directions, the largest circular gap has length at least $2\pi/N$. The midpoint direction $v$ of its complementary arc satisfies $u_i\cdot v\ge-c_N$ for each observer. Place the unit disk at center $t=(a+1)v$. Its distances from the origin range from $a$ to $a+2$, so it is contained in $E$. Each observer sees a point of that disk, since the maximum of $u_i\cdot q$ over it is $$1+u_i\cdot t\ \ge\ 1-(a+1)c_N\ >\ a.$$

For the obstruction, place $N+1$ equally spaced observers $p_i=au_i$ on the inner boundary. The center $t$ of any allowed unit disk has $|t|\ge a+1$. Some $u_i$ is within angle $\pi/(N+1)$ of $-t/|t|$. Its largest dot product over the disk is at most $$1-|t|c_{N+1}\ \le\ 1-(a+1)c_{N+1}\ <\ a.$$ That observer cannot see any point on the disk. Since all sets of at most $N$ observers work, the minimum obstruction size is exactly $N+1$. For the original question $N=3$, one may take $a=1/4$, $R=3$, and the four axis observers.

The strict inequality in the positive construction also permits moving its center outward slightly so that the entire target lies in the open annulus. Conversely, move the obstructing observers together a small distance outward from the inner circle. If disks worked for a sequence of such shifts tending to zero, compactness of centers and witness points would give an allowed disk and visible chords for the original inner-boundary observers in the closed annulus. This contradiction shows that the obstruction can also use strictly interior observers.

# AI Usage

OpenAI Dot developed the annulus construction, the tangent-half-plane criterion, and the exact angular bounds for the minimum number of obstructing observers. No computer certificate or formal proof software was used.

# AI Reviewers

An independent OpenAI reviewer checked the direct source wording, the annulus construction with its sharp witness sizes, and the strict interior variant.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Valentine, Frederick A. 1964. *Convex Sets*. New York: McGraw-Hill. <https://openlibrary.org/books/OL5889609M/Convex_sets>.




