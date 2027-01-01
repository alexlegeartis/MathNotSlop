import Mathlib.Topology.Perfect
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
open Set Filter Topology Metric
namespace Hoehner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => Metric.sphere (0:E) 1
lemma second_point [ConnectedSpace ↥S] [Nontrivial ↥S] (x : ↥S) {r : ℝ} (hr : 0 < r) :
    ∃ y : ↥S, y ≠ x ∧ dist y x < r := by
  have h : ball x r ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨y,hy,hn⟩ := Filter.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)
  exact ⟨y,hn,hy⟩

lemma glue_affine [ConnectedSpace ↥S] [Nontrivial ↥S] (X : ↥S → E)
    {r : ℝ} (hr : 0 < r)
    (hl : ∀ x : ↥S, ∃ a : ℝ, ∃ b : E, ∀ y : ↥S, dist y x < r → X y = a • (y:E) + b) :
    ∃ a : ℝ, ∃ b : E, ∀ y : ↥S, X y = a • (y:E) + b := by
  choose a b hab using hl
  let f := fun x => (a x,b x)
  have hf : IsLocallyConstant f := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro v
    apply Metric.isOpen_iff.mpr
    intro x hx
    change f x = v at hx
    refine ⟨r/2, by linarith, ?_⟩
    intro y hy
    change dist y x < r/2 at hy
    obtain ⟨z,hne,hz⟩ := second_point y (show 0 < r/2 by linarith)
    have he : (a y - a x) • ((z:E)-(y:E)) = 0 := by
      have h1 := (hab y z (by linarith)).symm.trans (hab x z (by linarith [dist_triangle z y x]))
      have h2 := (hab y y (by simpa using hr)).symm.trans (hab x y (by linarith))
      rw [sub_smul,smul_sub,smul_sub]
      rw [← add_sub_add_right_eq_sub (a y • (z:E)) (a y • (y:E)) (b y),h1,h2,add_sub_add_right_eq_sub,sub_self]
    have ea : a y = a x := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right
      (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
    have eb := (hab y y (by simpa using hr)).symm.trans (hab x y (by linarith))
    rw [ea] at eb
    change f y = v
    exact (Prod.ext ea (add_left_cancel eb) : f y = f x).trans hx
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥S)
  refine ⟨a x,b x,fun y => ?_⟩
  have e := hf.apply_eq_of_preconnectedSpace y x
  have ea : a y = a x := congrArg Prod.fst e
  have eb : b y = b x := congrArg Prod.snd e
  simpa only [ea,eb] using hab y y (by simpa using hr)
end Hoehner
