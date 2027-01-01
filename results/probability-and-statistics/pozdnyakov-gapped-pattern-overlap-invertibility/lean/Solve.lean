import Game
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

lemma first_relation {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) (y:Scenario m r→ℝ)
    (a:A) (w:List A) :
    capital π α y (a::w)= (α⁻¹)^w.length*(∑ j,pay π ((a::w).map some) j.val*y j)+capital π α y w := by
  unfold capital
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [List.map_cons,overlap_cons,List.length_map]
  ring

lemma kernel_first {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) (y:Scenario m r→ℝ)
    (ker:∀ i,∑ j,overlapMatrix π α i j*y j=0) (i:Scenario m r) :
    ∑ j,firstMatrix π i j*y j=0 := by
  have hz:=capital_zero hp hone hr ha ha1 y ker
  have hv:=rep_motif i
  have hg:=rep_good i
  cases e:representative i with
  | nil => rw [e] at hv; have H:=motif_length_pos hv; simp at H
  | cons a w =>
    have hgood:m.good (a::w):=e ▸ hg
    have ht:m.good w:=good_of_suffix hgood ⟨[a],rfl⟩
    have H:=first_relation π α y a w
    rw [hz _ hgood,hz _ ht,add_zero] at H
    have hc:0<(α⁻¹)^w.length:=pow_pos (inv_pos.mpr ha) _
    have H':∑ j,pay π ((a::w).map some) j.val*y j=0 :=
      (mul_eq_zero.mp H.symm).resolve_left hc.ne'
    simpa only [firstMatrix,e] using H'

/-- Trivial kernel for the literal reduced overlap matrix at every discount
0<α≤1 and both permitted marking conventions. -/
theorem kernel_zero {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) (y:Scenario m r→ℝ)
    (ker:∀ i,∑ j,overlapMatrix π α i j*y j=0) : ∀ i,y i=0 :=
  triangular (fun i:Scenario m r=>i.val.length) (fun i=>weight i.val) (firstMatrix π) y
    (first_diag hp) (first_shape hp hr) (kernel_first hp hone hr ha ha1 y ker)

end
end Poz
