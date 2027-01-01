import Levy
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

theorem lag_rep {m g : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) {b : RVec m} {a : Fin g→RVec m}
    {ν : Measure (RVec m)} (L : LKRep G b a ν) (h : ℕ) :
    cod P 0 (h:ℤ) = (∑ l, lag (ofR (a l)) h) + ∫ x, lag (jump x) h ∂ν := by
  rw [ma_lag H]
  have hi : ∀ k : Fin (m+1), Integrable (fun x => if hh : k.val+h<m+1 then
      jump x k * conj (jump x ⟨k.val+h,hh⟩) else 0) ν := by
    intro k
    by_cases hh : k.val+h<m+1
    · simpa only [dif_pos hh] using integrable_jump_pair L.2.1 k ⟨k.val+h,hh⟩
    · simp [hh]
  have he : ∀ k : Fin (m+1),
    (if hh : k.val+h<m+1 then cod G k ⟨k.val+h,hh⟩ else 0) =
      (∑ l, if hh : k.val+h<m+1 then ofR (a l) k * conj (ofR (a l) ⟨k.val+h,hh⟩) else 0) +
      (∫ x, if hh : k.val+h<m+1 then jump x k * conj (jump x ⟨k.val+h,hh⟩) else 0 ∂ν) := by
    intro k
    by_cases hh : k.val+h<m+1
    · simpa only [dif_pos hh] using lk_cod L k ⟨k.val+h,hh⟩
    · simp [hh]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_comm (f:=fun k l => if hh : (k : Fin (m+1)).val+h<m+1 then
    ofR (a l) k * conj (ofR (a l) ⟨k.val+h,hh⟩) else 0)]
  rw [←integral_finsetSum _ (fun k _ => hi k)]
  rfl

theorem constant_rep {m g : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) {b : RVec m} {a : Fin g→RVec m}
    {ν : Measure (RVec m)} (L : LKRep G b a ν) :
    cod P 0 0 = (((∑ l, mass (ofR (a l))) + ∫ x, mass (jump x) ∂ν : ℝ):ℂ) := by
  have he := lag_rep H L 0
  simpa only [Nat.cast_zero,lag_zero,Complex.ofReal_add,Complex.ofReal_sum,integral_complex_ofReal] using he

def processData (m : ℕ) (P : IDLaw ℤ) : Data m :=
  fun h => cod P 0 ((h.val+1:ℕ):ℤ)

theorem data_rep {m g : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) {b : RVec m} {a : Fin g→RVec m}
    {ν : Measure (RVec m)} (L : LKRep G b a ν) :
    processData m P = (∑ l, dat (ofR (a l))) + ∫ x, dat (jump x) ∂ν := by
  ext h
  change cod P 0 ((h.val+1:ℕ):ℤ) = ((∑ l, dat (ofR (a l))) + ∫ x, dat (jump x) ∂ν) h
  rw [Pi.add_apply, Finset.sum_apply]
  have he := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℂ) h).integral_comp_comm (integrable_jump_dat L.2.1)
  have he' : ((∫ x, dat (jump x) ∂ν) h) = ∫ x, lag (jump x) (h.val+1) ∂ν := he.symm
  rw [he']
  exact lag_rep H L (h.val+1)

theorem tail_zero {m : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) {h : ℕ} (hh : m<h) : cod P 0 (h:ℤ)=0 := by
  rw [ma_lag H]
  apply Finset.sum_eq_zero
  intro k hk
  rw [dif_neg (by omega)]

/-- Finite compression of the actual moments of every process. -/
theorem necessary_coeff (hh : HHPrior) (lk : LKPrior) {m : ℕ} (P : IDLaw ℤ)
    (hP : Class m P) :
    ∃ B : ℝ, cod P 0 0=(B:ℂ) ∧ FiniteCone B (processData m P) ∧
      (∀ h : ℕ, m<h → cod P 0 (h:ℤ)=0) := by
  obtain ⟨G,HG⟩ := hh.1 m P hP
  obtain ⟨g,b,a,ν,L⟩ := lk m G
  let B := (∑ l, mass (ofR (a l))) + ∫ x, mass (jump x) ∂ν
  refine ⟨B,constant_rep HG L,?_,fun h h' => tail_zero HG h'⟩
  rw [data_rep HG L]
  exact compress (fun l => ofR (a l)) (fun l => Or.inl (real_ofR (a l)))
    continuous_jump.measurable (integrable_mass_jump L.2.1) (fun x => Or.inr (circ_jump x))

end
end Codiff
