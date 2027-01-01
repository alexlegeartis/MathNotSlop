import Counterexample
open Set
open scoped ContDiff
namespace BM
noncomputable section

/-- All signed/unsigned averaging parameters are represented literally. -/
theorem weight_reflect {f : Pair→ℝ} (hf : Sym f) {t : ℝ} (ht : t∈weightSet f) :
    1-t∈weightSet f := by
  obtain ⟨h0,h1⟩ := (weight_exact hf).mp ht
  apply (weight_exact hf).mpr
  refine ⟨⟨by linarith [h0.2],by linarith [h0.1]⟩,?_⟩
  rw [show 2*(1-t)-1= -(2*t-1) by ring,abs_neg]
  exact h1

lemma mix_comp (s t : ℝ) (p : Pair) :
    mix s (mix t p)=mix (s*t+(1-s)*(1-t)) p := by
  apply Prod.ext <;> simp [mix] <;> ring

/-- Original Proposition 1's binary operation, credited to Burai–Makó. -/
theorem weight_comp {f : Pair→ℝ} {s t : ℝ} (hs : s∈weightSet f) (ht : t∈weightSet f) :
    s*t+(1-s)*(1-t)∈weightSet f := by
  have hs0 := hs.1.1
  have hs1 := hs.1.2
  have ht0 := ht.1.1
  have ht1 := ht.1.2
  refine ⟨⟨add_nonneg (mul_nonneg hs0 ht0)
    (mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)),?_⟩,?_⟩
  · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr ht1),mul_nonneg (sub_nonneg.mpr hs1) ht0]
  · intro p
    rw [←mix_comp]
    exact (hs.2 _).trans (ht.2 _)

/-- Corollary 2 of Burai–Makó in the real-plane setting; not a new result. -/
theorem midpoint_lsc {f : Pair→ℝ} (hf : Sym f) (hl : LowerSemicontinuous f)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hm : t∈weightSet f) :
    (1/2:ℝ)∈weightSet f := by
  have H := ((weight_exact hf).mp hm).2
  have hz : (0:ℝ)∈params f := by
    rcases monoid_zero_or_one (params_monoid f) (params_closed hl) with h|h
    · exact h
    · rw [h] at H
      have E : |2*t-1|=1 := H
      exact False.elim ((weight_abs_lt_one ht).ne E)
  apply (weight_exact hf).mpr
  exact ⟨by norm_num,by simpa using hz⟩

theorem any_function_classification (M : Set ℝ) :
    Monoid01 M ↔ ∃ f : Pair→ℝ, Sym f ∧ params f=M := by
  constructor
  · intro hM
    obtain ⟨f,hs,_,he⟩ := arbitrary_realization hM
    exact ⟨f,hs,he⟩
  · rintro ⟨f,_,rfl⟩
    exact params_monoid f

theorem lipschitz_classification (M : Set ℝ) :
    Monoid01 M ∧ IsClosed M ↔
      ∃ f : Pair→ℝ, Sym f ∧ (∀ p,f p∈Icc (0:ℝ) 1) ∧ LipschitzWith 2 f ∧ params f=M := by
  constructor
  · rintro ⟨hm,hc⟩
    exact lipschitz_realization hm hc
  · rintro ⟨f,_,_,hl,rfl⟩
    exact ⟨params_monoid f,params_closed hl.continuous.lowerSemicontinuous⟩

end
end BM
