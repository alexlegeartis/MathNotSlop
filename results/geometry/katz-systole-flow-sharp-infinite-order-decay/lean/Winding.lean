module

public import Lift
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! The lifted paths really do give infinite-order loops. Project onto the
circle in product coordinates and compute monodromy in the real cover. -/
noncomputable section
open Set unitInterval
namespace Katz
variable {m d : ℕ} {G : Model m d}

abbrev Circle1 := AddCircle (1 : ℝ)

/-- Sphere in ℂᵐ × ℝᵈ, in real product coordinates. -/
abbrev Round (G : Model m d) :=
  {p : (Fin m → ℂ) × (Fin d → ℝ) // (∑ i, ‖p.1 i‖^2) + (∑ i, p.2 i ^ 2) = G.R^2}

abbrev Product (G : Model m d) := Round G × Circle1

lemma phase_add (a b t : ℝ) : phase a t * phase b t = phase (a+b) t := by
  simp only [phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma mod_integer (k : ℤ) : ((k : ℝ) : Circle1) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp [zsmul_eq_mul]⟩

namespace Lift
variable (c : Lift G)

lemma τc : Continuous c.τ := continuous_iff_continuousAt.mpr fun s ↦ (c.τder s).continuousAt

/-- Untwisting by the lifted height. -/
def project (s : I) : Product G :=
  (⟨(fun j ↦ phase (-(G.θ j)) (c.τ s) * c.z j s, fun i ↦ c.w i s), by
    simpa using c.sphere s s.property⟩, (c.τ s : Circle1))

lemma project_cont : Continuous c.project := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact Continuous.prodMk (continuous_pi fun i ↦
      ((phase_cont _).comp (c.τc.comp continuous_subtype_val)).mul
        ((c.zc i).comp continuous_subtype_val))
      (continuous_pi fun i ↦ (c.wc i).comp continuous_subtype_val)
  · exact (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp
      (c.τc.comp continuous_subtype_val)

lemma project_closed : c.project 1 = c.project 0 := by
  refine Prod.ext (Subtype.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ c.fixed i))) ?_
  · change phase (-(G.θ j)) (c.τ 1) * c.z j 1 = phase (-(G.θ j)) (c.τ 0) * c.z j 0
    rw [c.twist, c.winding, ← mul_assoc]
    congr 1
    simp only [phase, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · change (↑(c.τ 1) : Circle1) = ↑(c.τ 0)
    rw [c.winding, AddCircle.coe_add, mod_integer, add_zero]

def loop : Path (c.project 0) (c.project 0) :=
  ⟨⟨c.project, c.project_cont⟩, rfl, c.project_closed⟩

def loopClass : FundamentalGroup (Product G) (c.project 0) :=
  FundamentalGroup.fromPath (.mk c.loop)

def circleClass : FundamentalGroup Circle1 ↑(c.τ 0) :=
  FundamentalGroup.map ContinuousMap.snd (c.project 0) c.loopClass

abbrev fiber := {r : ℝ // (r : Circle1) = ↑(c.τ 0)}

lemma translate (r : c.fiber) :
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy c.circleClass.asHom r).val =
      r.val + c.k := by
  let p := c.loop.map (continuous_snd : Continuous (Prod.snd : Product G → Circle1))
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have he : p 0 = (r.val : Circle1) := r.property.symm
  change cov.liftPath p.toContinuousMap r.val he 1 = _
  have hl : (fun s : I ↦ c.τ s + (r.val - c.τ 0)) = cov.liftPath p.toContinuousMap r.val he := by
    refine (cov.eq_liftPath_iff he).mpr ⟨(c.τc.comp continuous_subtype_val).add
      continuous_const, funext fun s ↦ ?_, ?_⟩
    · change (↑(c.τ s + (r.val - c.τ 0)) : Circle1) = ↑(c.τ s)
      rw [AddCircle.coe_add, AddCircle.coe_sub, r.property, sub_self, add_zero]
    · change c.τ 0 + (r.val - c.τ 0) = r.val
      ring
  rw [← hl]
  change c.τ 1 + (r.val - c.τ 0) = _
  rw [c.winding]
  ring

theorem infinite_order : ¬ IsOfFinOrder c.loopClass := by
  rintro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have e : c.circleClass ^ n = 1 := by erw [circleClass, ← map_pow, he, map_one]; rfl
  let r : c.fiber := ⟨c.τ 0, rfl⟩
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have ht (j : ℕ) : (cov.monodromy (c.circleClass ^ j).asHom r).val = r.val + j * (c.k : ℝ) := by
    induction j with
    | zero => erw [pow_zero, FundamentalGroup.one_def, cov.monodromy_refl]; simp; rfl
    | succ j ih =>
      erw [pow_succ', FundamentalGroup.mul_def, cov.monodromy_trans_apply, c.translate, ih]
      push_cast
      ring
  have t := ht n
  erw [e, FundamentalGroup.one_def, cov.monodromy_refl, id_eq] at t
  have hz : (n : ℝ) * c.k = 0 := by linarith only [t]
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Int.cast_ne_zero.mpr c.nz)) hz

end Lift
end Katz
