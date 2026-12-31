import Incidences

namespace SquareTwist

/-- Integer-scaled (factor ten) exact preimages of the rational overlap point. -/
def nearZU : Fin 6 → ZP := ![(89,90),(80,59),(109,100),(89,100),(119,60),(109,90)]
def nearZV : Fin 6 → ZP := ![(91,90),(81,60),(111,100),(91,100),(120,59),(111,90)]
def nearZT : Fin 6 → ZP := ![(50,51),(99,60),(71,100),(129,100),(101,60),(150,51)]

noncomputable def tenth (z : ZP) : P := ((z.1:ℝ)/10,(z.2:ℝ)/10)

def scaledInside (q : Quad) (z : ZP) : Prop := ∀ j : Fin 4,0<cz (smulZ 10 (q j)) (smulZ 10 (q (j+1))) z
instance instScaledInsideDec (q : Quad) (z : ZP) : Decidable (scaledInside q z) := by unfold scaledInside; infer_instance

lemma scaled_cross (a b z : ZP) : (cz (smulZ 10 a) (smulZ 10 b) z:ℝ)=100*cross (rp a) (rp b) (tenth z) := by
  simp [cz,smulZ,cross,rp,tenth]; ring

lemma scaled_inside_real {q : Quad} {z : ZP} (h : scaledInside q z) : openQ q (tenth z) := by
  intro j
  have hz : (0:ℝ)<(cz (smulZ 10 (q j)) (smulZ 10 (q (j+1))) z:ℝ) := by exact_mod_cast h j
  rw [scaled_cross] at hz; linarith

lemma near_exact (i : Fin 6) : (inc i).nearU=tenth (nearZU i) ∧ (inc i).nearV=tenth (nearZV i) ∧ (inc i).nearThird=tenth (nearZT i) := by
  fin_cases i <;> norm_num [inc,tenth,nearZU,nearZV,nearZT]

lemma near_scaled_inside (i : Fin 6) : scaledInside (faceQuad (inc i).u) (nearZU i) ∧
    scaledInside (faceQuad (inc i).v) (nearZV i) ∧ scaledInside (faceQuad (inc i).third) (nearZT i) := by
  fin_cases i <;> decide

lemma near_inside (i : Fin 6) : openQ (faceQuad (inc i).u) (inc i).nearU ∧
    openQ (faceQuad (inc i).v) (inc i).nearV ∧ openQ (faceQuad (inc i).third) (inc i).nearThird := by
  obtain ⟨hu,hv,ht⟩ := near_exact i
  rw [hu,hv,ht]
  exact ⟨scaled_inside_real (near_scaled_inside i).1,scaled_inside_real (near_scaled_inside i).2.1,scaled_inside_real (near_scaled_inside i).2.2⟩

lemma near_maps (i : Fin 6) : (tableMap (inc i).u).eval (inc i).nearU=(inc i).nearPoint ∧
    (tableMap (inc i).v).eval (inc i).nearV=(inc i).nearPoint ∧
    (tableMap (inc i).third).eval (inc i).nearThird=(inc i).nearPoint := by
  fin_cases i <;> norm_num [inc,table_A,table_B,table_R,table_D,table_C,mapB,mapR,mapD,mapC,Affine.id,Affine.eval]

/-- Each strict incidence occurs in every prospective folding (up to arbitrary
initial affine isometry), not merely in a chosen drawing. -/
theorem actual_strict_incidence (F : NecessaryFold) (i : Fin 6) :
    CreaseMeetsOpen F.maps (inc i).e (inc i).u (inc i).third := by
  refine ⟨(F.maps A).eval (rp (inc i).foldedPoint),⟨rp (inc i).creasePoint,inc_strict_crease i,?_⟩,
    ⟨rp (inc i).thirdPoint,inc_third_inside i,?_⟩⟩
  · rw [forced_table F (inc_five i).1,(inc_maps i).1]
  · rw [forced_table F (inc_five i).2.2,(inc_maps i).2]

/-- Every pair used by the order argument has a strict positive-area overlap;
indeed the exact rational witness lies in all three open faces simultaneously. -/
theorem actual_triple_overlap (F : NecessaryFold) (i : Fin 6) :
    TripleOverlap F.maps (inc i).u (inc i).v (inc i).third := by
  refine ⟨(F.maps A).eval (inc i).nearPoint,
    ⟨(inc i).nearU,(near_inside i).1,?_⟩,
    ⟨(inc i).nearV,(near_inside i).2.1,?_⟩,
    ⟨(inc i).nearThird,(near_inside i).2.2,?_⟩⟩
  · rw [forced_table F (inc_five i).1,(near_maps i).1]
  · rw [forced_table F (inc_five i).2.1,(near_maps i).2.1]
  · rw [forced_table F (inc_five i).2.2,(near_maps i).2.2]

lemma triple_pair_uv {F u v t} (h : TripleOverlap F u v t) : Overlap F u v := by
  obtain ⟨p,hu,hv,_⟩ := h; exact ⟨p,hu,hv⟩
lemma triple_pair_ut {F u v t} (h : TripleOverlap F u v t) : Overlap F u t := by
  obtain ⟨p,hu,_,ht⟩ := h; exact ⟨p,hu,ht⟩
lemma triple_pair_vt {F u v t} (h : TripleOverlap F u v t) : Overlap F v t := by
  obtain ⟨p,_,hv,ht⟩ := h; exact ⟨p,hv,ht⟩

/-- All six taco-tortilla comparison equalities follow from the general rule
on actual geometric overlaps, never assumed as separate data. -/
theorem exact_six_tacos (F : NecessaryFold) (i : Fin 6) : F.above (inc i).u (inc i).third=F.above (inc i).v (inc i).third :=
  F.taco (inc i).e (inc i).u (inc i).v (inc i).third (inc_adj i).1 (inc_adj i).2.1 (inc_adj i).2.2
    (actual_strict_incidence F i) (triple_pair_ut (actual_triple_overlap F i)) (triple_pair_vt (actual_triple_overlap F i))

end SquareTwist
