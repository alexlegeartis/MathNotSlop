import Transfer
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace Spiral
open Set TopologicalSpace
noncomputable section

/-- Exact normalized polar exponential; period one corresponds to 2*pi. -/
def unitExp (u : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I)
theorem unitExp_cont : Continuous unitExp := by unfold unitExp; fun_prop
theorem unitExp_periodic : Function.Periodic unitExp 1 := by
  intro u
  unfold unitExp
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨1,?_⟩
  push_cast
  ring

/-- Descend the genuine plane exponential through the AddCircle quotient. -/
def circleExp : Circle→ℂ := unitExp_periodic.lift
@[simp] theorem circleExp_ang (u : ℝ) : circleExp (ang u)=unitExp u := rfl

theorem circleExp_cont : Continuous circleExp :=
  continuous_coinduced_dom.mpr unitExp_cont

theorem circleExp_norm (z : Circle) : ‖circleExp z‖=1 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact Complex.norm_exp_ofReal_mul_I _

theorem circleExp_inj : Function.Injective circleExp := by
  intro x y h
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  change unitExp u=unitExp v at h
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hI := congrArg Complex.im hn
  simp [Complex.mul_im] at hI
  have he : (2*Real.pi)*(u-v-(n:ℝ))=0 := by linarith
  have huv : u=v+(n:ℝ) := by
    have hpi : (2*Real.pi)≠0 := by positivity [Real.pi_pos]
    have H := (mul_eq_zero.mp he).resolve_left hpi
    linarith
  change ang u=ang v
  rw [huv,ang_add_int]

def polar (p : P) : ℂ := (p.1:ℂ)*circleExp p.2
theorem polar_cont : Continuous polar :=
  (Complex.continuous_ofReal.comp continuous_fst).mul (circleExp_cont.comp continuous_snd)

theorem polar_norm {p : P} (hp : 0≤p.1) : ‖polar p‖=p.1 := by
  simp [polar,norm_mul,circleExp_norm,abs_of_nonneg hp]

theorem polar_inj_X : Set.InjOn polar X := by
  intro p hp q hq he
  have H := congrArg norm he
  rw [polar_norm (X_radius_pos hp).le,polar_norm (X_radius_pos hq).le] at H
  have h : circleExp p.2=circleExp q.2 := by
    change (p.1:ℂ)*circleExp p.2=(q.1:ℂ)*circleExp q.2 at he
    rw [H] at he
    exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt (X_radius_pos hq))) he
  exact Prod.ext H (circleExp_inj h)

def planeX : Set ℂ := polar '' X

theorem planeX_compact : IsCompact planeX := X_compact.image polar_cont
theorem planeX_connected : IsConnected planeX := X_connected.image _ polar_cont.continuousOn
theorem planeX_nondegenerate : ∃ p∈planeX, ∃ q∈planeX, p≠q := by
  obtain ⟨p,hp,q,hq,hpq⟩ := X_nondegenerate
  exact ⟨polar p,⟨p,hp,rfl⟩,polar q,⟨q,hq,rfl⟩,fun h => hpq (polar_inj_X hp hq h)⟩

def planeHomeo : X≃ₜplaneX := by
  let f : X→ℂ := fun p => polar p.val
  have hcont : Continuous f := polar_cont.comp continuous_subtype_val
  have hinj : Function.Injective f := fun p q h => Subtype.ext (polar_inj_X p.property q.property h)
  have hEmb := (hcont.isClosedEmbedding hinj).isEmbedding
  have he : range f=planeX := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
  exact hEmb.toHomeomorph.trans (Homeomorph.setCongr he)

theorem polar_circle_formula (s : Bool) (r u : ℝ) :
    polar (circleCurve s r u) =
      ((if s then 4-r else r):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I) := by
  cases s <;> simp [polar,circleCurve,embed,unitExp]
theorem polar_out_formula (s : Bool) {u : ℝ} (hu : 1≤u) :
    polar (outCurve s u) =
      ((if s then 3-c/u else 1+c/u):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I) := by
  unfold polar outCurve embed
  rw [offset_of_ge hu,circleExp_ang]
  cases s <;> simp [unitExp] <;> ring
theorem polar_in_formula (s : Bool) {u : ℝ} (hu : 1≤u) :
    polar (inCurve s u) =
      ((if s then 3+c/u else 1-c/u):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I) := by
  unfold polar inCurve embed
  rw [offset_of_ge hu,circleExp_ang]
  cases s <;> simp [unitExp] <;> ring
theorem polar_bridge_formula (u : ℝ) :
    polar (bridge u) =
      ((3-c+(2*c-2)*u:ℝ):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I) := rfl

/-- The known exact Kelley assertion from the source's Theorem 2.2(1).
This is the sole external prior theorem premise in the main corollary;
the new non-semi-Kelley theorem below is unconditional. -/
def CV2017Kelley : Prop := KelleySeqSpace planeX

theorem plane_no_intermediate (Y : Set (NonemptyCompacts planeX))
    (hCY : connectedMembers planeX⊆Y) : ¬ SemiKelleySpace Y :=
  no_intermediate_homeomorphic planeHomeo Y hCY

theorem plane_full_not_semikelley : ¬ SemiKelleySpace (NonemptyCompacts planeX) := by
  intro h
  exact full_actual_not_semikelley ((semikelley_homeo (ncHomeo planeHomeo)).mpr h)

theorem exact_original_answers (known : CV2017Kelley) :
    IsCompact planeX ∧ IsConnected planeX ∧ (∃ p∈planeX, ∃ q∈planeX, p≠q) ∧
    KelleyOpenSpace planeX ∧
    (∀ Y : Set (NonemptyCompacts planeX), connectedMembers planeX⊆Y → ¬SemiKelleySpace Y) ∧
    ¬SemiKelleySpace (NonemptyCompacts planeX) :=
  ⟨planeX_compact,planeX_connected,planeX_nondegenerate,KelleySeq_to_open known,
    plane_no_intermediate,plane_full_not_semikelley⟩

#print axioms circleExp_inj
#print axioms planeHomeo
#print axioms plane_no_intermediate
#print axioms plane_full_not_semikelley
#print axioms exact_original_answers
end
end Spiral
