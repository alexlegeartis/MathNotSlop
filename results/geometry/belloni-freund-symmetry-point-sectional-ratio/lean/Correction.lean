import Maximum
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- Exact projection formula for arbitrary coupling parameter. The original
-- note asserted equality with each entire factor even when epsilon > 1.
theorem projection_A_exact_inequalities {α ε : ℝ} (hε : 0≤ε) (m d : ℕ) :
    (xpart m d) '' K α ε m d={x | gA α m x≤1 ∧ ε*gA α m x≤1} := by
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩
    change gA α m (xpart m d p)+ε*gB α d (zpart m d p)≤1 ∧
      ε*gA α m (xpart m d p)+gB α d (zpart m d p)≤1 at hp
    exact ⟨by linarith [hp.1,mul_nonneg hε (gB_nonneg α d (zpart m d p))],
      by linarith [hp.2,gB_nonneg α d (zpart m d p)]⟩
  · intro hx
    refine ⟨((x,0),0),?_,rfl⟩
    change gA α m x+ε*gB α d 0≤1 ∧ ε*gA α m x+gB α d 0≤1
    simpa using hx

theorem projection_B_exact_inequalities {α ε : ℝ} (hε : 0≤ε) (m d : ℕ) :
    (zpart m d) '' K α ε m d={z | gB α d z≤1 ∧ ε*gB α d z≤1} := by
  ext z; constructor
  · rintro ⟨p,hp,rfl⟩
    change gA α m (xpart m d p)+ε*gB α d (zpart m d p)≤1 ∧
      ε*gA α m (xpart m d p)+gB α d (zpart m d p)≤1 at hp
    exact ⟨by linarith [hp.2,mul_nonneg hε (gA_nonneg α m (xpart m d p))],
      by linarith [hp.1,gA_nonneg α m (xpart m d p)]⟩
  · intro hz
    refine ⟨((0,z.1),z.2),?_,rfl⟩
    change gA α m 0+ε*gB α d z≤1 ∧ ε*gA α m 0+gB α d z≤1
    simpa using And.comm.mp hz

theorem projection_A_large {α ε : ℝ} (hε : 1≤ε) (m d : ℕ) :
    (xpart m d) '' K α ε m d=ε⁻¹•A α m := by
  have hp : 0<ε := by linarith
  rw [projection_A_exact_inequalities hp.le]
  ext x; constructor
  · rintro ⟨hx,hxe⟩
    refine ⟨ε•x,?_,?_⟩
    · change gA α m (ε•x)≤1; rw [gA_smul α m hp.le]; exact hxe
    · dsimp; rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩
    change gA α m y≤1 at hy
    have hinv : 0≤ε⁻¹ := inv_nonneg.mpr hp.le
    change gA α m (ε⁻¹•y)≤1 ∧ ε*gA α m (ε⁻¹•y)≤1
    rw [gA_smul α m hinv,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    exact ⟨(mul_le_mul_of_nonneg_left hy hinv).trans (by simpa using (inv_le_one₀ hp).mpr hε),hy⟩

theorem projection_B_large {α ε : ℝ} (hε : 1≤ε) (m d : ℕ) :
    (zpart m d) '' K α ε m d=ε⁻¹•B α d := by
  have hp : 0<ε := by linarith
  rw [projection_B_exact_inequalities hp.le]
  ext z; constructor
  · rintro ⟨hz,hze⟩
    refine ⟨ε•z,?_,?_⟩
    · change gB α d (ε•z)≤1; rw [gB_smul α d hp.le]; exact hze
    · dsimp; rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩
    change gB α d y≤1 at hy
    have hinv : 0≤ε⁻¹ := inv_nonneg.mpr hp.le
    change gB α d (ε⁻¹•y)≤1 ∧ ε*gB α d (ε⁻¹•y)≤1
    rw [gB_smul α d hinv,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    exact ⟨(mul_le_mul_of_nonneg_left hy hinv).trans (by simpa using (inv_le_one₀ hp).mpr hε),hy⟩

theorem projections_not_full_large {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 1<ε)
    {m d : ℕ} (hm : 0<m) (hma : 1≤(m:ℝ)*α) :
    (xpart m d) '' K α ε m d≠A α m ∧ (zpart m d) '' K α ε m d≠B α d := by
  have hε0 : 0≤ε := by linarith
  let x := (-α)•contact m none
  have hx : gA α m x=1 := contact_unit_gauge hα hα1 hm hma none
  have hmemx : x∈A α m := hx.le
  let z : Z d := (0,1)
  have hmemz : z∈B α d := by
    apply (B_mem_iff hα d z).mpr
    refine ⟨by change -α≤1; linarith,le_rfl,?_⟩
    intro i
    change -width α 1≤0 ∧ 0≤width α 1
    rw [width_one hα]; norm_num
  have hz : gB α d z=1 := le_antisymm hmemz (b_spos_le α d z)
  constructor
  · intro h
    have hc : x∈(xpart m d) '' K α ε m d := by rwa [h]
    rw [projection_A_exact_inequalities hε0] at hc
    have hbad : ε*gA α m x≤1 := hc.2
    rw [hx,mul_one] at hbad; linarith
  · intro h
    have hc : z∈(zpart m d) '' K α ε m d := by rwa [h]
    rw [projection_B_exact_inequalities hε0] at hc
    have hbad : ε*gB α d z≤1 := hc.2
    rw [hz,mul_one] at hbad; linarith

#print axioms projection_A_large
#print axioms projection_B_large
#print axioms projections_not_full_large
end
end BF
