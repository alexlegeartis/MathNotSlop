import Core
open Set Function MeasureTheory Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

def width0 (α : ℝ) : ℝ := 2*α/(1+α)
def slope (α : ℝ) : ℝ := (1-α)/(1+α)
def width (α s : ℝ) : ℝ := width0 α+slope α*s

theorem width0_pos {α : ℝ} (hα : 0<α) : 0<width0 α := by unfold width0; positivity
theorem slope_nonneg {α : ℝ} (hα : 0<α) (hα1 : α≤1) : 0≤slope α := by
  unfold slope; exact div_nonneg (sub_nonneg.mpr hα1) (by linarith)

theorem width_one {α : ℝ} (hα : 0<α) : width α 1=1 := by
  unfold width width0 slope
  field_simp [show 1+α≠0 by linarith]
  ring

theorem width_zero (α : ℝ) : width α 0=width0 α := by simp [width]

theorem width_le_one {α s : ℝ} (hα : 0<α) (hα1 : α≤1) (hs : s≤1) : width α s≤1 := by
  rw [←width_one hα]
  unfold width
  linarith [mul_le_mul_of_nonneg_left hs (slope_nonneg hα hα1)]

abbrev BIndex (d : ℕ) := Option (Bool ⊕ (Fin d × Bool))
def yProj (d : ℕ) (i : Fin d) : Z d→ₗ[ℝ]ℝ := (LinearMap.proj i : X d→ₗ[ℝ]ℝ).comp (LinearMap.fst ℝ (X d) ℝ)
def sProj (d : ℕ) : Z d→ₗ[ℝ]ℝ := LinearMap.snd ℝ (X d) ℝ

def bForm (α : ℝ) (d : ℕ) : BIndex d→ Z d→ₗ[ℝ]ℝ
  | none => 0
  | some (Sum.inl true) => sProj d
  | some (Sum.inl false) => (-α⁻¹) • sProj d
  | some (Sum.inr (i,true)) => (width0 α)⁻¹ • (yProj d i - slope α • sProj d)
  | some (Sum.inr (i,false)) => (width0 α)⁻¹ • (-yProj d i - slope α • sProj d)

def gB (α : ℝ) (d : ℕ) : Z d→ℝ := rowMax (bForm α d)
def B (α : ℝ) (d : ℕ) : Set (Z d) := {z | gB α d z≤1}

@[simp] theorem bForm_none (α : ℝ) (d : ℕ) (z : Z d) : bForm α d none z=0 := rfl
@[simp] theorem bForm_spos (α : ℝ) (d : ℕ) (z : Z d) :
    bForm α d (some (Sum.inl true)) z=z.2 := rfl
@[simp] theorem bForm_sneg (α : ℝ) (d : ℕ) (z : Z d) :
    bForm α d (some (Sum.inl false)) z= -z.2/α := by simp [bForm,sProj,div_eq_mul_inv,mul_comm]
@[simp] theorem bForm_ypos (α : ℝ) (d : ℕ) (i : Fin d) (z : Z d) :
    bForm α d (some (Sum.inr (i,true))) z=(z.1 i-slope α*z.2)/width0 α := by
  simp [bForm,yProj,sProj,div_eq_mul_inv,mul_comm]
@[simp] theorem bForm_yneg (α : ℝ) (d : ℕ) (i : Fin d) (z : Z d) :
    bForm α d (some (Sum.inr (i,false))) z=(-z.1 i-slope α*z.2)/width0 α := by
  simp [bForm,yProj,sProj,div_eq_mul_inv,mul_comm]

theorem gB_nonneg (α : ℝ) (d : ℕ) (z : Z d) : 0≤gB α d z :=
  rowMax_nonneg (bForm α d) none rfl z
@[simp] theorem gB_zero (α : ℝ) (d : ℕ) : gB α d (0:Z d)=0 := rowMax_zero _

theorem gB_smul (α : ℝ) (d : ℕ) {c : ℝ} (hc : 0≤c) (z : Z d) :
    gB α d (c•z)=c*gB α d z := rowMax_smul _ hc _

theorem b_spos_le (α : ℝ) (d : ℕ) (z : Z d) : z.2≤gB α d z := row_le_max (bForm α d) z (some (Sum.inl true))
theorem b_sneg_le (α : ℝ) (d : ℕ) (z : Z d) : -z.2/α≤gB α d z := by
  simpa [gB] using row_le_max (bForm α d) z (some (Sum.inl false))
theorem b_ypos_le (α : ℝ) (d : ℕ) (i : Fin d) (z : Z d) :
    (z.1 i-slope α*z.2)/width0 α≤gB α d z := by
  simpa [gB] using row_le_max (bForm α d) z (some (Sum.inr (i,true)))
theorem b_yneg_le (α : ℝ) (d : ℕ) (i : Fin d) (z : Z d) :
    (-z.1 i-slope α*z.2)/width0 α≤gB α d z := by
  simpa [gB] using row_le_max (bForm α d) z (some (Sum.inr (i,false)))

theorem B_mem_iff {α : ℝ} (hα : 0<α) (d : ℕ) (z : Z d) :
    z∈B α d ↔ -α≤z.2 ∧ z.2≤1 ∧ ∀ i : Fin d,-width α z.2≤z.1 i ∧ z.1 i≤width α z.2 := by
  have hw := width0_pos hα
  change gB α d z≤1 ↔ _
  constructor
  · intro hz
    have hh := (div_le_one hα).mp ((b_sneg_le α d z).trans hz)
    refine ⟨by linarith,(b_spos_le α d z).trans hz,?_⟩
    intro i
    have h1 := (div_le_one hw).mp ((b_yneg_le α d i z).trans hz)
    have h2 := (div_le_one hw).mp ((b_ypos_le α d i z).trans hz)
    unfold width
    exact ⟨by linarith,by linarith⟩
  · intro hz
    apply (rowMax_le_iff (bForm α d) z 1).mpr
    rintro (_|(_|⟨i,b⟩))
    · simp
    · rename_i b
      cases b
      · simp only [bForm_sneg]
        exact (div_le_one hα).mpr (by linarith [hz.1])
      · exact hz.2.1
    · cases b
      · simp only [bForm_yneg]
        apply (div_le_one hw).mpr
        have h := (hz.2.2 i).1
        unfold width at h
        linarith
      · simp only [bForm_ypos]
        apply (div_le_one hw).mpr
        have h := (hz.2.2 i).2
        unfold width at h
        linarith

theorem B_zero_interior {α : ℝ} (hα : 0<α) (d : ℕ) : (0:Z d)∈interior (B α d) := by
  have ho : IsOpen {z : Z d | gB α d z<1} := isOpen_lt (rowMax_cont _) continuous_const
  have hsub : {z : Z d | gB α d z<1}⊆B α d := by intro x hx; exact le_of_lt (show gB α d x<1 from hx)
  exact interior_mono hsub (by rw [ho.interior_eq]; change gB α d 0<1; simp)

theorem B_body {α : ℝ} (hα : 0<α) (hα1 : α≤1) (d : ℕ) : Body (B α d) := by
  have hclosed : IsClosed (B α d) := isClosed_le (rowMax_cont _) continuous_const
  have hsub : B α d⊆Icc (fun _ : Fin d=>-1) (fun _ : Fin d=>1) ×ˢ Icc (-α) 1 := by
    intro z hz
    have h := (B_mem_iff hα d z).mp hz
    have hw := width_le_one hα hα1 h.2.1
    exact ⟨⟨fun i=>by linarith [(h.2.2 i).1],fun i=>(h.2.2 i).2.trans hw⟩,h.1,h.2.1⟩
  refine ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub,?_,⟨0,B_zero_interior hα d⟩⟩
  intro x hx y hy a b ha hb hab
  have h := rowMax_combo (bForm α d) x y ha hb
  change gB α d x≤1 at hx
  change gB α d y≤1 at hy
  change gB α d (a • x+b • y)≤a*gB α d x+b*gB α d y at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb])

theorem gB_eq_zero {α : ℝ} (hα : 0<α) (d : ℕ) {z : Z d} : gB α d z=0 ↔ z=0 := by
  constructor
  · intro h
    have hs := b_spos_le α d z
    have ht := b_sneg_le α d z
    rw [h] at hs ht
    have hs0 : z.2=0 := by
      have hh := (div_le_iff₀ hα).mp ht
      linarith
    apply Prod.ext _ hs0
    funext i
    have h1 := b_ypos_le α d i z
    have h2 := b_yneg_le α d i z
    rw [h,hs0,mul_zero,sub_zero] at h1 h2
    have hh := (div_le_iff₀ (width0_pos hα)).mp h1
    have hj := (div_le_iff₀ (width0_pos hα)).mp h2
    change z.1 i=0
    linarith
  · rintro rfl; exact gB_zero α d

-- The sloped side rows are convex combinations of the opposite side row
-- and the top-height row after reflection by -alpha.
theorem slope_identity {α : ℝ} (hα : 0<α) :
    2*α*slope α=(1-α)*width0 α := by
  unfold slope width0
  ring

theorem gB_reflect {α : ℝ} (hα : 0<α) (hα1 : α≤1) (d : ℕ) (z : Z d) :
    gB α d ((-α) • z)≤gB α d z := by
  have hw := width0_pos hα
  have hαsq : α^2≤1 := by nlinarith
  have hne : 0≤1-α := sub_nonneg.mpr hα1
  apply (rowMax_le_iff (bForm α d) _ _).mpr
  rintro (_|(_|⟨i,b⟩))
  · simpa only [bForm_none] using gB_nonneg α d z
  · rename_i b
    cases b
    · simp only [bForm_sneg,Prod.smul_snd,smul_eq_mul]
      have he : -((-α)*z.2)/α=z.2 := by field_simp [hα.ne']
      rw [he]; exact b_spos_le α d z
    · simp only [bForm_spos,Prod.smul_snd,smul_eq_mul]
      have h := b_sneg_le α d z
      have hh := (div_le_iff₀ hα).mp h
      have hp := mul_le_mul_of_nonneg_left hh hα.le
      have hg := mul_le_mul_of_nonneg_right hαsq (gB_nonneg α d z)
      nlinarith
  · cases b
    · simp only [bForm_yneg,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
      have he : (-((-α)*z.1 i)-slope α*((-α)*z.2))/width0 α =
          α*((z.1 i-slope α*z.2)/width0 α)+(1-α)*z.2 := by
        field_simp [hw.ne']
        nlinarith only [congrArg (fun x=>x*z.2) (slope_identity hα)]
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left (b_ypos_le α d i z) hα.le,
        mul_le_mul_of_nonneg_left (b_spos_le α d z) hne]
    · simp only [bForm_ypos,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
      have he : (((-α)*z.1 i)-slope α*((-α)*z.2))/width0 α =
          α*((-z.1 i-slope α*z.2)/width0 α)+(1-α)*z.2 := by
        field_simp [hw.ne']
        nlinarith only [congrArg (fun x=>x*z.2) (slope_identity hα)]
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left (b_yneg_le α d i z) hα.le,
        mul_le_mul_of_nonneg_left (b_spos_le α d z) hne]

theorem rat_width0 {α : ℝ} (hα : RatReal α) : RatReal (width0 α) :=
  rat_div (rat_mul (show RatReal (2:ℝ) from ⟨2,by norm_num⟩) hα) (rat_add rat_one hα)

theorem rat_slope {α : ℝ} (hα : RatReal α) : RatReal (slope α) :=
  rat_div (rat_sub rat_one hα) (rat_add rat_one hα)

theorem rat_bForm {α : ℝ} (hα : RatReal α) {d : ℕ} (i : BIndex d) {z : Z d}
    (hy : ∀ j,RatReal (z.1 j)) (hs : RatReal z.2) : RatReal (bForm α d i z) := by
  rcases i with _|(_|⟨i,b⟩)
  · exact rat_zero
  · rename_i b; cases b
    · rw [bForm_sneg]; exact rat_div (rat_neg hs) hα
    · exact hs
  · cases b
    · rw [bForm_yneg]; exact rat_div (rat_sub (rat_neg (hy i)) (rat_mul (rat_slope hα) hs)) (rat_width0 hα)
    · rw [bForm_ypos]; exact rat_div (rat_sub (hy i) (rat_mul (rat_slope hα) hs)) (rat_width0 hα)

#print axioms B_body
#print axioms gB_reflect
end
end BF
