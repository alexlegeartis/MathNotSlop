import Measures
import Mathlib.MeasureTheory.VectorMeasure.Basic

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical
namespace BCD

abbrev SM := SignedMeasure C

def smap (f : C → C) : SM →ₗ[ℝ] SM := VectorMeasure.mapₗ f

theorem smap_comp (f g : C → C) (hf : Measurable f) (hg : Measurable g) (ν : SM) :
    smap g (smap f ν) = smap (g ∘ f) ν := by
  ext A hA
  simp [smap,VectorMeasure.map_apply,hA,hf,hg,hg hA,hg.comp hf,preimage_comp]

theorem map_toSigned (μ : Measure C) [IsFiniteMeasure μ] (f : C → C) (hf : Measurable f) :
    smap f μ.toSignedMeasure = (letI := μ.isFiniteMeasure_map f; (μ.map f).toSignedMeasure) := by
  letI := μ.isFiniteMeasure_map f
  ext A hA
  simp [smap,VectorMeasure.map_apply,hA,hf,Measure.toSignedMeasure_apply_measurable,
    hf hA,Measure.real_def,Measure.map_apply hf hA]

theorem signed_P (b : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ] :
    (P b p q μ).toSignedMeasure = (p:ℝ) • smap (Fpos b) μ.toSignedMeasure +
      (q:ℝ) • smap (Fneg b) μ.toSignedMeasure := by
  letI := μ.isFiniteMeasure_map (Fpos b)
  letI := μ.isFiniteMeasure_map (Fneg b)
  simp [P,map_toSigned,fp_meas,fn_meas,NNReal.smul_def]

theorem signed_fold_sum (b : C) (μ : Measure C) [IsFiniteMeasure μ] :
    smap (Fpos b) μ.toSignedMeasure + smap (Fneg b) μ.toSignedMeasure =
      μ.toSignedMeasure + smap (R b) μ.toSignedMeasure := by
  letI := μ.isFiniteMeasure_map (Fpos b)
  letI := μ.isFiniteMeasure_map (Fneg b)
  letI := μ.isFiniteMeasure_map (R b)
  rw [map_toSigned μ _ (fp_meas b),map_toSigned μ _ (fn_meas b),map_toSigned μ _ (R_meas b),
      ← Measure.toSignedMeasure_add,← Measure.toSignedMeasure_add]
  exact Measure.toSignedMeasure_congr (map_fold_sum b μ)

def J (b : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ] : SM :=
  (P b p q μ).toSignedMeasure - μ.toSignedMeasure

theorem J_mass (b : C) (p q : ℝ≥0) (hpq : p+q=1) (μ : Measure C) [IsFiniteMeasure μ] :
    J b p q μ univ = 0 := by
  simp [J,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,Measure.real_def,P_mass b p q hpq μ]

theorem J_anti (b : C) (p q : ℝ≥0) (hpq : p+q=1) (μ : Measure C) [IsFiniteMeasure μ] :
    smap (R b) (J b p q μ) = -J b p q μ := by
  have rf : R b ∘ Fpos b = Fneg b := funext (fold_reflect b)
  have rg : R b ∘ Fneg b = Fpos b := by
    funext x; change R b (Fneg b x) = Fpos b x
    rw [← fold_reflect b x]; exact R_invol b _
  have hsum := signed_fold_sum b μ
  have hc : (p:ℝ)+(q:ℝ)=1 := by exact_mod_cast hpq
  unfold J
  rw [signed_P,map_sub,map_add,map_smul,map_smul,smap_comp _ _ (fp_meas b) (R_meas b),
    smap_comp _ _ (fn_meas b) (R_meas b),rf,rg]
  -- Replace one sum of reflected folds by ν plus its reflection.
  have H : ((p:ℝ) • smap (Fneg b) μ.toSignedMeasure + (q:ℝ) • smap (Fpos b) μ.toSignedMeasure) +
      ((p:ℝ) • smap (Fpos b) μ.toSignedMeasure + (q:ℝ) • smap (Fneg b) μ.toSignedMeasure) =
      μ.toSignedMeasure + smap (R b) μ.toSignedMeasure := by
    calc _ = ((p:ℝ)+(q:ℝ)) • (smap (Fpos b) μ.toSignedMeasure + smap (Fneg b) μ.toSignedMeasure) := by
          rw [add_smul,smul_add,smul_add]; abel
      _ = _ := by rw [hc,one_smul,hsum]
  apply sub_eq_zero.mp
  calc _ = ((p:ℝ) • smap (Fneg b) μ.toSignedMeasure + (q:ℝ) • smap (Fpos b) μ.toSignedMeasure) +
          ((p:ℝ) • smap (Fpos b) μ.toSignedMeasure + (q:ℝ) • smap (Fneg b) μ.toSignedMeasure) -
          (μ.toSignedMeasure + smap (R b) μ.toSignedMeasure) := by abel
    _ = 0 := by rw [H,sub_self]

theorem J_mix (b : C) (p q a d : ℝ≥0) (had : a+d=1) (μ : Measure C)
    [IsFiniteMeasure μ] (hstat : K b p q a d μ = μ) :
    (a:ℝ) • J 0 p q μ + (d:ℝ) • J b (1/2) (1/2) μ = 0 := by
  have h := Measure.toSignedMeasure_congr hstat
  have hc : (a:ℝ)+(d:ℝ)=1 := by exact_mod_cast had
  simp only [K,Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul] at h
  have h' : (a:ℝ) • (P 0 p q μ).toSignedMeasure +
      (d:ℝ) • (P b (1/2) (1/2) μ).toSignedMeasure = μ.toSignedMeasure := h
  unfold J
  rw [smul_sub,smul_sub,sub_add_sub_comm,h',← add_smul,hc,one_smul,sub_self]

theorem anti_both (b : C) (p q a d : ℝ≥0) (hpq : p+q=1) (had : a+d=1)
    (ha : a≠0) (μ : Measure C) [IsFiniteMeasure μ] (hstat : K b p q a d μ = μ) :
    smap (R b) (J 0 p q μ) = -J 0 p q μ := by
  have e := J_mix b p q a d had μ hstat
  have e' := congrArg (smap (R b)) e
  rw [map_add,map_smul,map_smul,map_zero,J_anti b (1/2) (1/2) (by norm_num) μ] at e'
  have eq : (a:ℝ) • (smap (R b) (J 0 p q μ) + J 0 p q μ) = 0 := by
    -- Cancel the two opposite second-current terms.
    rw [smul_add]
    calc _ = ((a:ℝ) • smap (R b) (J 0 p q μ) + (d:ℝ) • -J b (1/2) (1/2) μ) +
        ((a:ℝ) • J 0 p q μ + (d:ℝ) • J b (1/2) (1/2) μ) := by rw [smul_neg]; abel
      _ = 0 := by rw [e',e,zero_add]
  have e0 := (smul_eq_zero.mp eq).resolve_left (by exact_mod_cast ha)
  exact eq_neg_of_add_eq_zero_left e0

-- The classical irrational rotation uniqueness is a generic input about signed circle measures.
def RotationRigidity : Prop := ∀ b : C, addOrderOf (b+b) = 0 → ∀ ν : SM,
    smap (T b) ν = ν → ν univ = 0 → ν = 0

theorem split_stationary (rot : RotationRigidity) (b : C) (hb : addOrderOf (b+b)=0)
    (p q a d : ℝ≥0) (hpq : p+q=1) (had : a+d=1) (ha : a≠0) (hd : d≠0)
    (μ : Measure C) [IsFiniteMeasure μ] (hstat : K b p q a d μ = μ) :
    P 0 p q μ = μ ∧ P b (1/2) (1/2) μ = μ := by
  have ha₁ := J_anti 0 p q hpq μ
  have ha₂ := anti_both b p q a d hpq had ha μ hstat
  have hT : smap (T b) (J 0 p q μ) = J 0 p q μ := by
    rw [← R_comp b,← smap_comp _ _ (R_meas 0) (R_meas b),ha₁,map_neg,ha₂,neg_neg]
  have jz := rot b hb _ hT (J_mass 0 p q hpq μ)
  have jz₂ : J b (1/2) (1/2) μ = 0 := by
    have h := J_mix b p q a d had μ hstat
    rw [jz,smul_zero,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hd)
  exact ⟨Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp jz),
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp jz₂)⟩
end BCD
