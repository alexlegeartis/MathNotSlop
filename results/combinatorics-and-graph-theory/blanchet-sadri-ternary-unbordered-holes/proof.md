# Ternary unbordered partial words: three exact counterexamples 

Source: Francine Blanchet-Sadri, Emily Allen, Cameron Byrum and Robert Mercaş, “How Many Holes Can an Unbordered Partial Word Contain?”, LATA 2009, LNCS 5457, Springer, pp. 176–187, DOI https://doi.org/10.1007/978-3-642-00982-2_15. Section 3.2, printed p. 185, Conjecture 1 is that their lower bound is tight: the maximum number H₃(n) of holes in an unbordered ternary partial word of length n equals n−⌈2√(n+3)⌉+2 for all n≥6. Scanned proceedings page 197: https://www.nzdr.ru/data/media/biblio/kolxoz/Cs/CsLn/L/Language%20and%20Automata%20Theory%20and%20Applications%2C%203%20conf.%2C%20LATA%202009%28LNCS5457%2C%20Springer%2C%202009%29%28ISBN%209783642009815%29%28765s%29_CsLn_.pdf#page=197. The OCR corrupts radical/ceiling in the conjecture line; the immediately preceding sentence explicitly refers to the tightness of Proposition 7, whose very first proof line has the full n+3 under the radical and the ceiling; its threshold cases and the independently visually verified Theorem 7 in Saarela–Vanhatalo 2026 p. 3 reproduce that bound. The original conjecture is corroborated by its preceding tightness statement, the author thesis and the subsequent 2026 formulation; the author Mercaş's Repetitions in Partial Words (2010), §5.4.2 p. 105 repeats it, official thesis source https://repositori.urv.cat/repositori/getDocument/TDX%3A579?ds=Memoria&mime=application%2Fpdf#page=114. The conjecture would also be false under the malformed OCR with +3 outside the radical. A plain floor with +3 *inside* the radical contradicts the immediately preceding claimed tightness and their threshold cases; do not infer that interpretation just from OCR.

Exact result: H₃(54)=41, H₃(62)=48, H₃(70)=55; the conjecture predicts 40, 47, 54. The construction and inequalities are algebraic, not exhaustive computational searches. No assertion of the first failing length, of a complete formula at other lengths, or of effects on the ternary increment conjecture.

Proof. A partial word has letters or holes (universally compatible undefined symbols). A border of length n−d exists if and only if every index pair at distance d with both entries defined has the same letter. Thus, for each d=1,…,n−1 we need one unequal-letter pair at distance d.

For integer q≥1 put L=8q+13 and index the word by 0,…,L. Assign a to A={0,1,2,L−2,L−1}, b to B={4q+5,L−3,L}, and c to C={6+4j:0≤j<q}. All other positions are holes. These support sets are disjoint: C lies in [6,4q+2], the isolated B position is 4q+5, and the terminal positions start at L−3. There are q+8 letters. Write b₀=4q+5. The following six adjacent distance slabs are all realized:
- 1,2 from {L−2,L−1}−{L−3}.
- 3,…,4q+2: for j=0,…,q−1, C−{0,1,2} gives 4+4j,5+4j,6+4j; b₀−C gives exactly 3+4j.
- 4q+3,…,4q+5 from b₀−{0,1,2}.
- 4q+6,4q+7 from {L−2,L−1}−b₀.
- 4q+8,…,L−6: all four high positions L−3,L−2,L−1,L have colors a or b; subtracting each 6+4j gives a full consecutive interval of four lengths, and the q intervals abut. Extreme endpoints are L−9−4(q−1)=4q+8 and L−6.
- L−5,…,L from {L−3,L}−{0,1,2}, the two three-term intervals abutting.
Only differing colors are subtracted. These slabs partition [1,L], so the words are unbordered.

For q=5,6,7 respectively, L+1=54,62,70 and the numbers of holes are 41,48,55. If a ternary partial word has r defined positions, with letter counts x,y,z, the number of unequal-letter unordered pairs is xy+yz+zx≤⌊r²/3⌋ by sum of squares. This elementary bound is the k=3 instance of original Proposition 2, fully credited. Unbordered words require at least L such pairs to cover L distances. If r≤q+7, then the upper bound is 48,56,65 respectively, all strictly below L=53,61,69. The three values are consequently exact. Integer comparisons for the conjecture: 15²<4·57<16², 16²<4·65<17², 17²<4·73<18².

Independent local definition replay (not the proof, same research lane): direct V8 enumeration of unequal-letter pair distances returned no missing values; the words were:
54 aaa...c...c...c...c...c..b........................baab
62 aaa...c...c...c...c...c...c..b............................baab
70 aaa...c...c...c...c...c...c...c..b................................baab


Independent AI mathematical review and source comparison passed; no external or formal verification.
