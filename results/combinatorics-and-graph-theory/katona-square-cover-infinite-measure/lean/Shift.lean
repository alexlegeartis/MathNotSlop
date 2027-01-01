import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Katona
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
abbrev Ω := ℕ → Bool
abbrev G (r : ℕ) := FreeGroup (Fin (r+1))
abbrev Gen (r : ℕ) := Fin (r+1) × Bool
instance (r : ℕ) : Countable (G r) :=
  FreeGroup.toWord_injective.countable
instance (r : ℕ) : Infinite (G r) := by
  apply Infinite.of_injective (fun n : ℕ => FreeGroup.of (0 : Fin (r+1)) ^ n)
  intro n m h
  have H := congrArg FreeGroup.norm h
  simpa only [FreeGroup.norm_of_pow] using H
noncomputable def en (r : ℕ) : ℕ ≃ G r :=
  Classical.choice inferInstance
def gen (r : ℕ) (s : Gen r) : G r := FreeGroup.mk [s]
theorem gen_inv (r : ℕ) (s : Gen r) :
    (gen r s)⁻¹ = gen r (s.1, !s.2) := by
  simp [gen,FreeGroup.inv_mk,FreeGroup.invRev]
noncomputable def perm (r : ℕ) (g : G r) : ℕ ≃ ℕ :=
  (en r).trans ((Equiv.mulLeft g⁻¹).trans (en r).symm)
noncomputable def shift (r : ℕ) (g : G r) (x : Ω) : Ω := fun n => x (perm r g n)
theorem shift_apply (r : ℕ) (g : G r) (x : Ω) (n : ℕ) :
    shift r g x n = x ((en r).symm (g⁻¹ * en r n)) := rfl
theorem shift_one r x : shift r (1 : G r) x = x := by
  funext n
  simp [shift_apply]
theorem shift_mul r (g h : G r) x : shift r (g*h) x = shift r g (shift r h x) := by
  funext n
  simp [shift_apply,mul_assoc]
theorem shift_inv r (g : G r) x : shift r g⁻¹ (shift r g x) = x := by
  rw [← shift_mul,inv_mul_cancel,shift_one]
theorem shift_cont r (g : G r) : Continuous (shift r g) :=
  continuous_pi fun n => continuous_apply (perm r g n)
noncomputable def coin : Measure Bool := uniformOn univ
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
theorem coin_single (b : Bool) : coin {b} = 1/2 := by
  rw [coin,uniformOn_univ]
  simp
noncomputable def pi : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)
instance : IsProbabilityMeasure pi := by unfold pi; infer_instance
theorem shift_mp r (g : G r) : MeasurePreserving (shift r g) pi pi := by
  refine ⟨(shift_cont r g).measurable,?_⟩
  unfold pi
  have he : shift r g = MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool) (perm r g).symm := by
    funext x n
    simp [shift,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => coin) (perm r g).symm
def cyl (n : ℕ) (a : Fin n → Bool) : Set Ω := {x | ∀ i : Fin n, x i.val = a i}
theorem cyl_meas n a : MeasurableSet (cyl n a) := by
  classical
  rw [show cyl n a = ⋂ i : Fin n, (fun x : Ω => x i.val) ⁻¹' {a i} by ext x; simp [cyl]]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)
theorem cyl_mass n a : pi (cyl n a) = (1/2:ℝ≥0∞)^n := by
  classical
  let t : ℕ → Set Bool := fun k => if h : k < n then {a ⟨k,h⟩} else univ
  have he : cyl n a = (↑(Finset.range n) : Set ℕ).pi t := by
    ext x; simp only [cyl,mem_setOf_eq,mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro h k hk; simpa [t,hk] using h ⟨k,hk⟩
    · intro h i; simpa [t,i.isLt] using h i.val i.isLt
  rw [he,pi,Measure.infinitePi_pi _ (fun k hk => by simp [t,Finset.mem_range.mp hk])]
  calc
    _ = ∏ k ∈ Finset.range n, (1/2:ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp only [t,dif_pos (Finset.mem_range.mp hk),coin_single]
    _ = _ := by simp
theorem pi_null (x : Ω) : pi {x} = 0 := by
  have h (n : ℕ) : pi {x} ≤ (1/2:ℝ≥0∞)^n := by
    rw [← cyl_mass n (fun i => x i.val)]
    apply measure_mono
    intro y hy
    simp only [mem_singleton_iff] at hy
    simp [hy,cyl]
  have H := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1/2:ℝ≥0∞)<1 by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds H h) bot_le
instance : NullSingletonClass pi := ⟨pi_null⟩
def free (r : ℕ) : Set Ω := {x | ∀ g : G r, shift r g x = x → g = 1}
theorem free_meas r : MeasurableSet (free r) := by
  classical
  rw [show free r = ⋂ g : G r, {x | shift r g x = x → g = 1} by ext x; simp [free]]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g = 1
  · simp [hg]
  · have H : MeasurableSet {x : Ω | shift r g x = x} := (isClosed_eq (shift_cont r g) continuous_id).measurableSet
    have he : {x : Ω | shift r g x = x → g = 1} = {x : Ω | shift r g x = x}ᶜ := by ext x; simp [hg]
    rw [he]; exact H.compl
end Katona
