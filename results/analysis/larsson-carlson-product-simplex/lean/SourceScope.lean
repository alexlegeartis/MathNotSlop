import Pad
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology Finset
namespace Carlson
noncomputable section

/-- Literal pre-existing sufficient implication of Larsson (2003) Thm 5,
for a positive finite number of sigma-finite factors. -/
def LarssonPositive : Prop := ∀ p:Params,∀ (k n:ℕ),0<n→k≤n→∀ s:Fin k→ℝ,
    (∀ i,0≤s i)→Region p k s→UniversalAt p k n s

/-- The excluded empty product is a single point of mass one, so its
inequality is immediate. This also handles k=0 without any nonempty premise. -/
lemma empty_product (p:Params) (k:ℕ) (s:Fin k→ℝ) : UniversalAt p k 0 s := by
  intro Ω m μ hμ w hprod
  let x : ∀ i:Fin 0,Ω i := fun i=>Fin.elim0 i
  have he : ({x}:Set (∀ i:Fin 0,Ω i))=univ := by
    apply Set.eq_univ_of_forall
    intro y
    show y=x
    funext i; exact Fin.elim0 i
  have hm : Measure.pi μ univ=1 := by rw [←he,Measure.pi_singleton]; simp
  refine ⟨1,?_⟩
  intro f hf H0 H1 h0 h1 b0 b1
  have ef : ∀ y, f y=f x := by intro y; congr 1; funext i; exact Fin.elim0 i
  have hnorm (d:ℝ) (hd:0≤d) : L d (Measure.pi μ) f=(f x:ℝ≥0∞) := by
    have H := L_indicator (μ:=Measure.pi μ) hd (E:=univ) MeasurableSet.univ (by rw [hm]; simp) (f x)
    have Hf : indic univ (f x)=f := by funext y; simp [indic,ef y]
    rw [Hf,hm,ENNReal.one_rpow,mul_one] at H
    exact H
  have hT : mulF (productWeights w).w f=f := by funext y; simp [productWeights,mulF]
  have hB0 : mulF (productWeights w).w0 f=f := by funext y; simp [productWeights,mulF]
  have hB1 : mulF (productWeights w).w1 f=f := by funext y; simp [productWeights,mulF]
  unfold Bound at *
  rw [hB0,hnorm _ p.d0_nonneg] at b0
  rw [hB1,hnorm _ p.d1_nonneg] at b1
  rw [hT,hnorm _ p.d_nonneg,ENNReal.coe_le_coe,one_mul]
  calc
    _ = f x^p.θ*f x^(1-p.θ) := by
      rw [←NNReal.rpow_add_of_nonneg _ p.θ_pos.le (sub_nonneg.mpr p.θ_lt.le),show p.θ+(1-p.θ)=1 by ring,NNReal.rpow_one]
    _ ≤ _ := mul_le_mul' (NNReal.rpow_le_rpow (ENNReal.coe_le_coe.mp b0) p.θ_pos.le)
      (NNReal.rpow_le_rpow (ENNReal.coe_le_coe.mp b1) (sub_nonneg.mpr p.θ_lt.le))

theorem source_sufficiency (prior:LarssonPositive) : LarssonSufficiency := by
  intro p k s hs hr n hkn
  by_cases hn:0<n
  · exact prior p k n hn hkn s hs hr
  · have ez:n=0 := by omega
    subst n
    exact empty_product p k s

end
end Carlson
