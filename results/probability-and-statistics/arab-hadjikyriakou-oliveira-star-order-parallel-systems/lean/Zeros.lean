import Crossing
open Set
namespace ExpStar
noncomputable section

lemma root_between_up (f:ℝ→ℝ) (hf:Continuous f) {a b:ℝ} (hab:a<b)
    (ha:f a<0) (hb:0<f b) : ∃ t, a<t ∧ t<b ∧ f t=0 := by
  have hz : (0:ℝ)∈Icc (f a) (f b) := ⟨ha.le,hb.le⟩
  obtain ⟨x,hx,he⟩:=intermediate_value_Icc hab.le hf.continuousOn hz
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
  · intro h; rw [←h] at he; linarith
  · intro h; rw [h] at he; linarith

lemma root_between (f:ℝ→ℝ) (hf:Continuous f) {a b:ℝ} (hab:a<b)
    (h:(f a<0 ∧ 0<f b) ∨ (0<f a ∧ f b<0)) : ∃ t, a<t ∧ t<b ∧ f t=0 := by
  rcases h with h|h
  · exact root_between_up f hf hab h.1 h.2
  · obtain ⟨x,hx,hx',he⟩:=root_between_up (fun t=>-f t) hf.neg hab (by linarith [h.1]) (by linarith [h.2])
    exact ⟨x,hx,hx',by linarith⟩

/-- The prescribed signs imply arbitrarily many distinct positive zeros at
one fixed scale. There is a reversal of comparison on every gap. -/
theorem arbitrarily_many_zeros (m:ℕ) (hm:0<m) :
  ∃ (lam theta:Fin (m+2)→ℕ) (zeros:Fin m→ℝ),
    (∀ i,0<lam i ∧ 0<theta i) ∧
    StrictMajorized (fun i=>(lam i:ℝ)) (fun i=>(theta i:ℝ)) ∧
    StrictAnti zeros ∧ ∀ j,0<zeros j ∧ cdf (fun i=>(lam i:ℝ)) (zeros j)=cdf (fun i=>(theta i:ℝ)) (8*zeros j) := by
  let sig : Fin (m+1)→Bool := fun i=>decide (i.val%2=0)
  obtain ⟨lam,theta,times,hpos,hmaj,htanti,htpos,hsig⟩:=crossing_grid (k:=m+1) (by omega) sig
  let f:ℝ→ℝ:=fun t=>cdf (fun i=>(lam i:ℝ)) t-cdf (fun i=>(theta i:ℝ)) (8*t)
  have hf:Continuous f:=(cdf_cont _).sub ((cdf_cont _).comp (continuous_const.mul continuous_id))
  have hroot:∀ j:Fin m,∃ z, times j.succ<z ∧ z<times j.castSucc ∧ f z=0:=by
    intro j
    have H:=root_between f hf (htanti (Fin.castSucc_lt_succ (i := j)))
    apply H
    have h1:=hsig j.succ
    have h2:=hsig j.castSucc
    change (if decide ((j.val+1)%2=0) then _ else _) at h1
    change (if decide (j.val%2=0) then _ else _) at h2
    by_cases h:j.val%2=0
    · have h':(j.val+1)%2≠0:=by omega
      simp only [decide_eq_false h',Bool.false_eq_true,if_false] at h1
      simp only [decide_eq_true h,if_true] at h2
      exact Or.inl ⟨sub_neg.mpr h1,sub_pos.mpr h2⟩
    · have h':(j.val+1)%2=0:=by omega
      simp only [decide_eq_true h',if_true] at h1
      simp only [decide_eq_false h,Bool.false_eq_true,if_false] at h2
      exact Or.inr ⟨sub_pos.mpr h1,sub_neg.mpr h2⟩
  choose z hz1 hz2 hz3 using hroot
  refine ⟨lam,theta,z,hpos,hmaj,?_,fun j=>⟨(htpos j.succ).trans (hz1 j),sub_eq_zero.mp (hz3 j)⟩⟩
  intro i j hij
  have h: i.succ≤j.castSucc:=by
    change i.val+1≤j.val
    exact hij
  exact (hz2 j).trans (((htanti.antitone h)).trans_lt (hz1 i))
end
end ExpStar
