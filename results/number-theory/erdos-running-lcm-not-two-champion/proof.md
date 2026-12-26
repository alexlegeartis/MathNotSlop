# Running least common multiples are not always two-champions (1995)

## Question and theorem
[Erdős 1995, Part I.13, p.172](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=8) suggests that M_m=lcm(1,…,m) might be r-champions, meaning that the smallest integer g_r(M_m) not a sum of at most r distinct divisors exceeds g_r(t) for every t<M_m.

This is false already at r=2, m=7.

The odd divisors of 420 below 53 are 1,3,5,7,15,21,35. Their complements to 53 are 52,50,48,46,38,32,18, none dividing 420. Thus 53 is neither one divisor nor a sum of two divisors, so g₂(420)≤53.

For 360, all integers 1,…,6 and 8 divide 360 and 7=1+6. For d in {8,12,15,20,24,30,36,40,45}, the interval [d+1,d+6] consists of sums of two distinct divisors. Their union covers [9,51] because successive d differ by at most 6. Finally 52=12+40 and 53=8+45. Hence g₂(360)≥54>53≥g₂(420). Because 360<420=M₇, M₇ is not a two-champion.

For optional exact values:

```python
def g2(n):
    d = [i for i in range(1, n+1) if n%i == 0]
    s = set(d) | {a+b for i,a in enumerate(d) for b in d[i+1:]}
    return next(i for i in range(1,2*n+1) if i not in s)
assert g2(360)==59 and g2(420)==53
```

The computation is not needed for the proof. No classification or factorial-champion claim. No prize.
