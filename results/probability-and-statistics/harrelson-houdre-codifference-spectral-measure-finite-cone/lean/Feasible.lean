import Companion
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Codiff
noncomputable section

/-- Literal real and imaginary finite polynomial equations: each slot is
real or circular. All h=0,..,m moments are included. -/
def Feasible (m : ℕ) (c : Fin (m+1)→ℂ) : Prop :=
  ∃ (t : Fin (2*m+1)→ℝ) (a b : Fin (2*m+1)→Fin (m+1)→ℝ),
    (∀ l,0≤t l) ∧
    (∀ l,(∀ k,b l k=0) ∨ (∀ k,2*a l k+a l k^2+b l k^2=0)) ∧
    ∀ h : Fin (m+1),
      (c h).re = ∑ l,t l*(∑ k : Fin (m+1),
        if hk : k.val+h.val<m+1 then
          a l k*a l ⟨k.val+h.val,hk⟩+b l k*b l ⟨k.val+h.val,hk⟩ else 0) ∧
      (c h).im = ∑ l,t l*(∑ k : Fin (m+1),
        if hk : k.val+h.val<m+1 then
          b l k*a l ⟨k.val+h.val,hk⟩-a l k*b l ⟨k.val+h.val,hk⟩ else 0)

def FourierTail (m : ℕ) (μ : Measure Circle) : Prop :=
  ∀ h : ℕ, m<h → momentZ μ (h:ℤ)=0

theorem finite_coeff_iff (m : ℕ) (c : Fin (m+1)→ℂ) :
    Feasible m c ↔
      ∃ (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m),
        (∀ l,0≤t l) ∧ (∀ l,RealVec (v l) ∨ Circ (v l)) ∧
        ∀ h : Fin (m+1), c h=∑ l,(t l:ℂ)*lag (v l) h.val := by
  constructor
  · rintro ⟨t,a,b,ht,hv,hc⟩
    let v : Fin (2*m+1)→Vec m := fun l k => ⟨a l k,b l k⟩
    refine ⟨t,v,ht,?_,?_⟩
    · intro l
      rcases hv l with H|H
      · exact Or.inl H
      · right
        intro k
        simpa [v,Complex.normSq_apply,pow_two,add_assoc] using H k
    · intro h
      apply Complex.ext
      · rw [(hc h).1]
        simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        congr 1
        funext l
        congr 1
        unfold lag
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro k hk
        split_ifs with h
        · simp [v,Complex.mul_re,Complex.conj_re,Complex.conj_im]
        · rfl
      · rw [(hc h).2]
        simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        congr 1
        funext l
        congr 1
        unfold lag
        rw [Complex.im_sum]
        apply Finset.sum_congr rfl
        intro k hk
        split_ifs with h
        · simp [v,Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring
        · rfl
  · rintro ⟨t,v,ht,hv,hc⟩
    refine ⟨t,fun l k => (v l k).re,fun l k => (v l k).im,ht,?_,?_⟩
    · intro l
      rcases hv l with H|H
      · exact Or.inl H
      · right
        intro k
        simpa [Circ,Complex.normSq_apply,pow_two,add_assoc] using H k
    · intro h
      rw [hc h]
      constructor
      · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        congr 1
        funext l
        congr 1
        unfold lag
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro k hk
        split_ifs with h
        · simp [Complex.mul_re,Complex.conj_re,Complex.conj_im]
        · rfl
      · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        congr 1
        funext l
        congr 1
        unfold lag
        rw [Complex.im_sum]
        apply Finset.sum_congr rfl
        intro k hk
        split_ifs with h
        · simp [Complex.mul_im,Complex.conj_re,Complex.conj_im]; ring
        · rfl

theorem exact_feasibility (hh : HHPrior) (lk : LKPrior) (gen : FiniteGenPrior)
    (uq : FourierUnique) (m : ℕ) (μ : Measure Circle) [IsFiniteMeasure μ] :
    Occurs m μ ↔ FourierTail m μ ∧ Feasible m (fun h => momentZ μ (h.val:ℤ)) := by
  rw [harrelson_houdre hh lk gen uq,finite_coeff_iff]
  constructor
  · rintro ⟨t,v,ht,hv,rfl⟩
    refine ⟨?_,t,v,ht,hv,?_⟩
    · intro h hh
      rw [density_lag t v ht h]
      exact Finset.sum_eq_zero fun l _ => by rw [lag_large (v l) hh,mul_zero]
    · intro h
      exact density_lag t v ht h.val
  · rintro ⟨hTail,t,v,ht,hv,hc⟩
    refine ⟨t,v,ht,hv,uq μ _ inferInstance (finite_density t v) (all_moments_pos ?_)⟩
    intro h
    rw [density_lag t v ht h]
    by_cases hle : h≤m
    · exact hc ⟨h,by omega⟩
    · rw [hTail h (by omega)]
      symm
      exact Finset.sum_eq_zero fun l _ => by rw [lag_large (v l) (by omega),mul_zero]

theorem fourier_tail_all {m : ℕ} {μ : Measure Circle} :
    FourierTail m μ ↔ ∀ h : ℤ, (m:ℤ) < |h| → momentZ μ h=0 := by
  constructor
  · intro H h hh
    cases h with
    | ofNat h =>
      change (m:ℤ) < |(h:ℤ)| at hh
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at hh
      exact H h (by omega)
    | negSucc h =>
      change (m:ℤ) < |-((h+1:ℕ):ℤ)| at hh
      rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)] at hh
      change momentZ μ (-((h+1:ℕ):ℤ))=0
      rw [moment_neg,H (h+1) (by omega),map_zero]
  · intro H h hh
    apply H
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega

end
end Codiff
