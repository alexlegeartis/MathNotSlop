import FiveMaps

namespace SquareTwist

structure Incidence where
  e : CreaseID
  u : Face
  v : Face
  third : Face
  foldedPoint : ZP
  creasePoint : ZP
  thirdPoint : ZP
  t : ℝ
  nearPoint : P
  nearU : P
  nearV : P
  nearThird : P

/-- The six strict incidences in the note, plus exact rational points just on
the common folded side verifying every overlap on which a comparison is used. -/
noncomputable def inc : Fin 6 → Incidence := ![
  ⟨eBR,B,R,A,(5,5),(9,9),(5,5),2/5,(5,51/10),(89/10,9),(91/10,9),(5,51/10)⟩,
  ⟨eAB,A,B,R,(8,6),(8,6),(10,6),3/4,(8,59/10),(8,59/10),(81/10,6),(99/10,6)⟩,
  ⟨eRD,R,D,B,(4,7),(11,10),(7,10),1/2,(4,69/10),(109/10,10),(111/10,10),(71/10,10)⟩,
  ⟨eBR,B,R,D,(4,5),(9,10),(13,10),1/2,(4,51/10),(89/10,10),(91/10,10),(129/10,10)⟩,
  ⟨eDC,D,C,R,(8,6),(12,6),(10,6),1/4,(8,61/10),(119/10,6),(12,59/10),(101/10,6)⟩,
  ⟨eRD,R,D,C,(5,7),(11,9),(15,5),2/5,(5,69/10),(109/10,9),(111/10,9),(15,51/10)⟩]

lemma inc_adj (i : Fin 6) : Adj (inc i).e (inc i).u (inc i).v ∧ (inc i).third≠(inc i).u ∧ (inc i).third≠(inc i).v := by
  fin_cases i <;> decide
lemma inc_five (i : Fin 6) : IsFive (inc i).u ∧ IsFive (inc i).v ∧ IsFive (inc i).third := by
  fin_cases i <;> decide

/-- A relative-interior parameter is certified at each actual crease. -/
lemma inc_param (i : Fin 6) : 0<(inc i).t ∧ (inc i).t<1 ∧
    rp (inc i).creasePoint=mix (rp (crease (inc i).e).full.edge.a) (rp (crease (inc i).e).full.edge.b) (inc i).t := by
  fin_cases i
  · change 0<(2/5:ℝ) ∧ (2/5:ℝ)<1 ∧ rp (9,9)=mix (rp (9,5)) (rp (9,15)) (2/5:ℝ)
    norm_num [rp,mix]
  · change 0<(3/4:ℝ) ∧ (3/4:ℝ)<1 ∧ rp (8,6)=mix (rp (5,9)) (rp (9,5)) (3/4:ℝ)
    norm_num [rp,mix]
  · change 0<(1/2:ℝ) ∧ (1/2:ℝ)<1 ∧ rp (11,10)=mix (rp (11,5)) (rp (11,15)) (1/2:ℝ)
    norm_num [rp,mix]
  · change 0<(1/2:ℝ) ∧ (1/2:ℝ)<1 ∧ rp (9,10)=mix (rp (9,5)) (rp (9,15)) (1/2:ℝ)
    norm_num [rp,mix]
  · change 0<(1/4:ℝ) ∧ (1/4:ℝ)<1 ∧ rp (12,6)=mix (rp (11,5)) (rp (15,9)) (1/4:ℝ)
    norm_num [rp,mix]
  · change 0<(2/5:ℝ) ∧ (2/5:ℝ)<1 ∧ rp (11,9)=mix (rp (11,5)) (rp (11,15)) (2/5:ℝ)
    norm_num [rp,mix]

lemma inc_strict_crease (i : Fin 6) : edgeOpen (crease (inc i).e).full.edge (rp (inc i).creasePoint) :=
  ⟨(inc i).t,(inc_param i).1,(inc_param i).2.1,(inc_param i).2.2⟩

/-- All six third-face points are *strictly* interior, checked against all four
original sides, with the exact forced map carrying them to the noted point. -/
lemma inc_third_inside (i : Fin 6) : openQ (faceQuad (inc i).third) (rp (inc i).thirdPoint) := by
  have hz : ∀ j : Fin 4,0<cz (faceQuad (inc i).third j) (faceQuad (inc i).third (j+1)) (inc i).thirdPoint := by
    fin_cases i <;> decide
  intro j; rw [←cz_cast]; exact_mod_cast hz j

lemma inc_maps (i : Fin 6) : (tableMap (inc i).u).eval (rp (inc i).creasePoint)=rp (inc i).foldedPoint ∧
    (tableMap (inc i).third).eval (rp (inc i).thirdPoint)=rp (inc i).foldedPoint := by
  fin_cases i <;> norm_num [inc,table_A,table_B,table_R,table_D,table_C,mapB,mapR,mapD,mapC,Affine.id,Affine.eval,rp]

end SquareTwist
