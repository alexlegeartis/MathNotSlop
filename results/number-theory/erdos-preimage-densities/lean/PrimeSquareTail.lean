import ShortValuation

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem finite_square_tail (P : ℕ) (hP : 0<P) (s : Finset ℕ) (hs : ∀ i∈s, P < i) :
    (∑ p∈s, (1:ℝ)/(p:ℝ)^2)≤1/P := by
  let f (t : ℕ) := (1:ℝ)/((P:ℝ)+(t:ℝ)+1)^2
  have hp : (0:ℝ)<P := by exact_mod_cast hP
  have H (M : ℕ) : (∑ t∈Finset.range M, f t)≤1/(P:ℝ)-1/((P:ℝ)+(M:ℝ)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      simp only [f,Nat.cast_succ]
      let b : ℝ := (P:ℝ)+(M:ℝ)
      have hb : 0<b := by dsimp[b]; positivity
      have hb1 : 0<b+1 := by positivity
      have hb' : (1:ℝ)/(b+1)^2 ≤ 1/b-1/(b+1) := by
        field_simp
        nlinarith
      rw [←add_assoc]
      change _+1/(b+1)^2≤1/(P:ℝ)-1/(b+1)
      change _≤1/(P:ℝ)-1/b at ih
      linarith
  let M := s.sup id
  have hmap (p : ℕ) (h : p∈s) : p-(P+1) ∈ Finset.range M := by
    have H := Finset.le_sup (f:=id) h
    change p≤M at H
    exact Finset.mem_range.mpr (by have := hs p h; omega)
  have he (p : ℕ) (h : p∈s) : f (p-(P+1))=1/(p:ℝ)^2 := by
    have H : P+(p-(P+1))+1=p := by have := hs p h; omega
    dsimp[f]
    exact congrArg (fun z : ℝ => 1/z^2) (by exact_mod_cast H)
  calc
    _ = ∑ p∈s, f (p-(P+1)) := by
      apply Finset.sum_congr rfl
      intro p hp'
      exact (he p hp').symm
    _ = ∑ t∈s.image (fun p=>p-(P+1)), f t := by
      symm
      apply Finset.sum_image
      intro x hx z hz he'
      have H₁ := hs x hx
      have H₂ := hs z hz
      change x-(P+1)=z-(P+1) at he'
      omega
    _ ≤ ∑ t∈Finset.range M, f t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp ht
        exact hmap p hp'
      · intro i _ _
        unfold f
        positivity
    _ ≤ _ := (H M).trans (sub_le_self _ (by positivity))

#print axioms finite_square_tail
end ErdosMultiplicity
