import Criterion
import Bands
import Mathlib.MeasureTheory.Measure.WithDensity
open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) {s : ℝ} [OuterRegular μ]

def Epos (s : ℝ) : Set C := {x | 0<L T μ s x ∧ L T μ s x<∞}
theorem Epos_measurable (s : ℝ) : MeasurableSet (Epos T μ s) :=
  (measurableSet_lt measurable_const (L_measurable T μ s)).inter
    (measurableSet_lt (L_measurable T μ s) measurable_const)

theorem density_restrict (hs : 0<s) :
    (μH[s] : Measure C).restrict (Epos T μ s)=
      (μ.restrict (Epos T μ s)).withDensity (fun x=>(L T μ s x)⁻¹) := by
  let lam : Measure C := μH[s]
  let f : C→ℝ≥0∞ := fun x=>(L T μ s x)⁻¹
  let ν := μ.withDensity f
  have hf : Measurable f := show Measurable ((L T μ s)⁻¹) from (L_measurable T μ s).inv
  have hcomp (A : Set C) (hA : MeasurableSet A) (hAE : A⊆Epos T μ s)
      (r : ℝ≥0∞) (hr : 1<r) (hrf : r<∞) : lam A≤r*ν A ∧ ν A≤r*lam A := by
    let l (n : ℕ) : ℝ≥0∞ := Real.toNNReal (((Encodable.decode (α:=ℚ) n).getD 0 : ℚ):ℝ)
    let B (n : ℕ) : Set C := A∩{x | 0<l n ∧ l n<L T μ s x ∧ L T μ s x<r*l n}
    have hlf (n : ℕ) : l n<∞ := ENNReal.coe_lt_top
    have hm (n : ℕ) : MeasurableSet (B n) := by
      by_cases h : 0<l n
      · change MeasurableSet (A ∩ {x | 0<l n ∧ l n<L T μ s x ∧ L T μ s x<r*l n})
        rw [show {x | 0<l n ∧ l n<L T μ s x ∧ L T μ s x<r*l n} = {x | l n<L T μ s x} ∩ {x | L T μ s x<r*l n} by ext x; simp [h]]
        exact hA.inter ((measurableSet_lt measurable_const (L_measurable T μ s)).inter
          (measurableSet_lt (L_measurable T μ s) measurable_const))
      · simp [B,h]
    have hu : A=⋃n,B n := by
      apply Set.Subset.antisymm
      · intro x hx
        have hL : 0<L T μ s x ∧ L T μ s x<∞ := hAE hx
        have hd : L T μ s x/r<L T μ s x := by
          apply (ENNReal.div_lt_iff (.inl (zero_lt_one.trans hr).ne') (.inl hrf.ne)).mpr
          have hh := (ENNReal.mul_lt_mul_iff_right hL.1.ne' hL.2.ne).mpr hr
          simpa using hh
        obtain ⟨q,_,hql,hqu⟩:=ENNReal.lt_iff_exists_rat_btwn.mp hd
        have hqpos : (0:ℝ≥0∞)<Real.toNNReal (q:ℝ) :=
          (ENNReal.div_pos hL.1.ne' hrf.ne).trans hql
        have hqprod : L T μ s x<r*(Real.toNNReal (q:ℝ):ℝ≥0∞) := by
          rw [mul_comm]
          exact (ENNReal.div_lt_iff (.inl (zero_lt_one.trans hr).ne') (.inl hrf.ne)).mp hql
        apply mem_iUnion.mpr
        refine ⟨Encodable.encode q,hx,?_⟩
        simpa [l] using And.intro hqpos (And.intro hqu hqprod)
      · exact iUnion_subset fun _=>inter_subset_left
    have hband (n : ℕ) (S : Set C) (hS : MeasurableSet S) (hSB : S⊆B n) :
        lam S≤r*ν S ∧ ν S≤r*lam S := by
      by_cases h0 : 0<l n
      · have ht : r*l n<∞ := ENNReal.mul_lt_top hrf (hlf n)
        have hle : l n*lam S≤μ S :=
          high_comparison T μ s h0 (hlf n) (fun x hx=>(hSB hx).2.2.1)
        have hge : μ S≤(r*l n)*lam S :=
          low_comparison T μ hs hS (ENNReal.mul_pos (zero_lt_one.trans hr).ne' h0.ne') ht (fun x hx=>(hSB hx).2.2.2)
        have hprod (x : C) (hx : x∈S) : L T μ s x*(L T μ s x)⁻¹=1 := by
          have h : 0<L T μ s x ∧ L T μ s x<∞ := hAE (hSB hx).1
          exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne
        have hi : l n*ν S≤μ S := by
          rw [withDensity_apply f hS,←lintegral_const_mul _ hf,←one_mul (μ S),←setLIntegral_const S 1]
          apply setLIntegral_mono' hS
          intro x hx
          change l n*(L T μ s x)⁻¹≤1
          rw [←hprod x hx]
          gcongr
          exact (hSB hx).2.2.1.le
        have hu : μ S≤(r*l n)*ν S := by
          rw [withDensity_apply f hS,←lintegral_const_mul _ hf,←one_mul (μ S),←setLIntegral_const S 1]
          apply setLIntegral_mono' hS
          intro x hx
          change 1≤(r*l n)*(L T μ s x)⁻¹
          rw [←hprod x hx]
          gcongr
          exact (hSB hx).2.2.2.le
        exact band_estimate h0.ne' (hlf n).ne hle hge hi hu
      · have he : S=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact h0 (hSB hx).2.1
        simp [he]
    exact ⟨glue_bands lam ν r A B hm hu (fun n S hS hSB=>(hband n S hS hSB).1),
      glue_bands ν lam r A B hm hu (fun n S hS hSB=>(hband n S hS hSB).2)⟩
  have heq (A : Set C) (hA : MeasurableSet A) (hAE : A⊆Epos T μ s) : lam A=ν A := by
    have hden : Tendsto (fun n=>1+rho n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add rho_zero
    have hp (n : ℕ) := hcomp A hA hAE (1+rho n) (ENNReal.lt_add_right ENNReal.one_ne_top (rho_pos n).ne')
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
    apply le_antisymm
    · have ht : Tendsto (fun n=>(1+rho n)*ν A) atTop (𝓝 (ν A)) := by
        simpa using ENNReal.Tendsto.mul_const hden (b:=ν A) (Or.inl one_ne_zero)
      exact ge_of_tendsto ht (Eventually.of_forall fun n=>(hp n).1)
    · have ht : Tendsto (fun n=>(1+rho n)*lam A) atTop (𝓝 (lam A)) := by
        simpa using ENNReal.Tendsto.mul_const hden (b:=lam A) (Or.inl one_ne_zero)
      exact ge_of_tendsto ht (Eventually.of_forall fun n=>(hp n).2)
  change lam.restrict (Epos T μ s)=(μ.restrict (Epos T μ s)).withDensity f
  rw [←restrict_withDensity (Epos_measurable T μ s),show μ.withDensity f=ν from rfl]
  apply Measure.ext
  intro A hA
  rw [restrict_apply hA,restrict_apply hA]
  exact heq _ (hA.inter (Epos_measurable T μ s)) inter_subset_right

theorem infinite_density_null [IsFiniteMeasure μ] :
    (μH[s] : Measure C) {x | L T μ s x=∞}=0 := by
  let A : Set C := {x | L T μ s x=∞}
  let l := (μH[s] : Measure C) A
  have hf : l<∞ := by
    have h := high_comparison T μ s zero_lt_one ENNReal.one_lt_top (A:=A) (fun x hx=>by rw [hx];exact ENNReal.one_lt_top)
    rw [one_mul] at h
    exact h.trans_lt (measure_lt_top μ A)
  change l=0
  by_contra hn
  let q := (μ A+1)/l
  have hq : 0<q := ENNReal.div_pos (by simp) hf.ne
  have hqf : q<∞ := ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ A,ENNReal.one_lt_top⟩).ne hn
  have h := high_comparison T μ s hq hqf (A:=A) (fun x hx=>by rw [hx];exact hqf)
  change q*l≤μ A at h
  change (μ A+1)/l*l≤μ A at h
  rw [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hn hf.ne,mul_one] at h
  exact not_le_of_gt (ENNReal.lt_add_right (measure_ne_top μ A) one_ne_zero) h
#print axioms density_restrict
#print axioms infinite_density_null
end
end PB
