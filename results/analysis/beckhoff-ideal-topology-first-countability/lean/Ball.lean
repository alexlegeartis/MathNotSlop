import Concrete
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Algebra
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
/-- The weak-star unit ball of the complex dual. Its topology is the pointwise
topology on all vectors. This is equivalent (via Riesz) to the weak Hilbert
unit ball used in the paper. -/
def BallSet (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] : Set (H→ℂ) :=
  {f | (∀ x y, f (x+y)=f x+f y) ∧ (∀ c:ℂ, ∀ x, f (c • x)=c*f x) ∧
    ∀ x, ‖f x‖≤‖x‖}
abbrev K (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := BallSet H
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem ball_add (f : K H) (x y : H) : f.val (x+y)=f.val x+f.val y := f.2.1 x y
theorem ball_smul (f : K H) (c : ℂ) (x : H) : f.val (c • x)=c*f.val x := f.2.2.1 c x
theorem ball_bound (f : K H) (x : H) : ‖f.val x‖≤‖x‖ := f.2.2.2 x
theorem ball_zero (f : K H) : f.val 0=0 := by
  simpa using ball_smul f 0 (0:H)
theorem ball_closed : IsClosed (BallSet H) := by
  have ha (x y : H) : IsClosed {f : H→ℂ | f (x+y)=f x+f y} :=
    isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have hs (c : ℂ) (x : H) : IsClosed {f : H→ℂ | f (c • x)=c*f x} :=
    isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply x))
  have hb (x : H) : IsClosed {f : H→ℂ | ‖f x‖≤‖x‖} :=
    isClosed_le (continuous_apply _).norm continuous_const
  have he : BallSet H = (⋂ x : H, ⋂ y : H, {f | f (x+y)=f x+f y}) ∩
      (⋂ c : ℂ, ⋂ x : H, {f | f (c • x)=c*f x}) ∩
      (⋂ x : H, {f | ‖f x‖≤‖x‖}) := by
    ext f; simp only [BallSet,mem_setOf_eq,mem_inter_iff,mem_iInter]; tauto
  rw [he]
  exact ((isClosed_iInter fun x => isClosed_iInter (ha x)).inter
    (isClosed_iInter fun c => isClosed_iInter (hs c))).inter (isClosed_iInter hb)
theorem ball_compact : IsCompact (BallSet H) := by
  apply (isCompact_pi_infinite (fun x : H => isCompact_closedBall (0:ℂ) ‖x‖)).of_isClosed_subset ball_closed
  intro f hf x
  simpa [Metric.mem_closedBall,dist_zero_right] using hf.2.2 x
instance : CompactSpace (K H) := isCompact_iff_compactSpace.mp ball_compact
def zeroK : K H := ⟨0,by constructor <;> simp⟩
instance : Nonempty (K H) := ⟨zeroK⟩
def radial (f : K H) (z : ℂ) (hz : ‖z‖≤1) : K H :=
  ⟨fun x => z*f.val x,by
    constructor
    · intro x y; dsimp; rw [ball_add,mul_add]
    · constructor
      · intro c x; dsimp; rw [ball_smul]; ring
      · intro x
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by simpa using ball_bound f x)⟩
@[simp] theorem radial_apply (f : K H) (z : ℂ) (hz : ‖z‖≤1) (x : H) :
    (radial f z hz).val x=z*f.val x := rfl
def ev (x : H) : C(K H,ℂ) := ⟨fun f => f.val x,(continuous_apply x).comp continuous_subtype_val⟩
@[simp] theorem ev_apply (x : H) (f : K H) : ev x f=f.val x := rfl
theorem ev_add (x y : H) : ev (x+y)=ev x+ev y := by ext f; exact ball_add f x y
theorem ev_smul (c : ℂ) (x : H) : ev (c • x)=c • ev x := by ext f; exact ball_smul f c x
theorem ev_norm_le (x : H) : ‖ev x‖≤‖x‖ := by
  exact (ContinuousMap.norm_le (ev x) (norm_nonneg x)).mpr (fun f => ball_bound f x)
def testPoint (x : H) (hx : ‖x‖≠0) : K H :=
  ⟨fun y => (‖x‖:ℂ)⁻¹*⟪x,y⟫_ℂ,by
    constructor
    · intro y z; dsimp; rw [inner_add_right,mul_add]
    · constructor
      · intro c y; dsimp; rw [inner_smul_right]; ring
      · intro y
        rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
        calc
          _ ≤ ‖x‖⁻¹*(‖x‖*‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
          _ = ‖y‖ := by rw [← mul_assoc,inv_mul_cancel₀ hx,one_mul]⟩
theorem testPoint_norm (x : H) (hx : ‖x‖≠0) : ‖(testPoint x hx).val x‖=‖x‖ := by
  change ‖(‖x‖:ℂ)⁻¹*⟪x,x⟫_ℂ‖=‖x‖
  rw [inner_self_eq_norm_sq_to_K]
  change ‖(‖x‖:ℂ)⁻¹*(‖x‖:ℂ)^2‖=_
  rw [pow_two,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hx),one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
theorem ev_norm (x : H) : ‖ev x‖=‖x‖ := by
  apply le_antisymm (ev_norm_le x)
  by_cases hx : ‖x‖=0
  · rw [hx]; positivity
  · rw [← testPoint_norm x hx]
    exact ContinuousMap.norm_coe_le_norm (ev x) (testPoint x hx)
theorem ev_continuous : Continuous (ev (H:=H)) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hsub : ev (x-y)=ev x-ev y := by
    rw [sub_eq_add_neg,ev_add,← neg_one_smul ℂ y,ev_smul,neg_one_smul,← sub_eq_add_neg]
  simp only [dist_eq_norm,NNReal.coe_one,one_mul,← hsub,ev_norm,le_rfl]
theorem ev_separates (x y : K H) (hxy : x≠y) : ∃ h : H, ev h x≠ev h y := by
  by_contra! h
  exact hxy (Subtype.ext (funext h))
end
end Beckhoff
