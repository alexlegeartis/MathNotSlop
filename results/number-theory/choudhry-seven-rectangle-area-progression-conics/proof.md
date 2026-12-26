# Seven rectangle areas in arithmetic progression on conics (2014)

## Question and answer

Choudhry's 2014 paper, pp. 55 and 57, asks for six (and speculates seven) positive integer points on a parabola whose coordinate products form an arithmetic progression, and seven on an ellipse or hyperbola. We obtain seven on each of a parabola and ellipse, and arbitrary finite lengths on hyperbolas.

## Parabolas

For any integer R≥20 and t∈{−8,−7,−1,0,1,7,8}, put x=R+t, y=t²−Rt+R²−85. All coordinates are positive integers: x≥R−8 and y≥3R²/4−85. Eliminating t gives the genuine parabola y=x²−3Rx+3R²−85. Its coordinate product is xy=R³−85R+t³−85t. The odd cubic takes values −84,−252,−168 at t=1,7,8 respectively. Thus the seven products are R³−85R+84j for j=−3,...,3. There are infinitely many such parabolas.

## Ellipse

The ellipse 3(x−9)²+6(x−9)(y−6)+7(y−6)²=112 is nondegenerate: its quadratic form matrix has positive first leading minor 3 and determinant 12. The points listed below all satisfy this equation, as is verified directly; their products are consecutive terms of an arithmetic progression.

| (x,y) | xy |
|---|---:|
| (1,10) | 10 |
| (12,1) | 12 |
| (2,7) | 14 |
| (16,1) | 16 |
| (9,2) | 18 |
| (4,5) | 20 |
| (2,11) | 22 |

## Hyperbolas

For an arbitrary positive length N, choose R=lcm(2,3,…,N+1). The hyperbola (x−R)y=−R is nondegenerate (a translate of uv=−R). For y=2,…,N+1 take x=R−R/y; these are positive integers and xy=R(y−1), giving the N-term arithmetic progression R,2R,…,NR. This lies within the original paper's general rational-coefficient conic Eq. (1).

The three constructions answer Choudhry's existence questions, including the stronger speculation on seven parabola points. No claim is made for Brown's narrower conjecture concerning conics centered at the origin.

## References and review

A. Choudhry, Arithmetic progressions of rectangles on a conic, Notes on Number Theory and Discrete Mathematics 20(4) (2014), 53–57, [pp. 55, 57](https://nntdm.net/papers/nntdm-20/NNTDM-20-4-53-57.pdf). Choudhry's prior five/six constructions are credited. K. Brown, [No Progression of Four Rectangles On A Conic](https://mathpages.com/home/kmath512/kmath512.htm), for the narrower question and later discussion. No exact prior resolution was located in the checked literature and contemporary archives. Independent AI mathematical review passed. No human peer review or Lean certification claimed.

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale. [Overview](https://mathnotslop.github.io/overview/).
