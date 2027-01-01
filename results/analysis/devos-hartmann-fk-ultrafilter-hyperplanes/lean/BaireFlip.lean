import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Data.Finset.Fin
import Mathlib.Tactic
open Filter Set Topology
namespace FKHyper
private def toggle (s : Finset ℕ) (x : ℕ → Bool) (i : ℕ) : Bool :=
  if i ∈ s then !(x i) else x i
private lemma toggle_cont (s : Finset ℕ) : Continuous (toggle s) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s
  · simpa only [toggle, if_pos h, Function.comp_def] using
      (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i (A := fun _ : ℕ => Bool))
  · simpa only [toggle, if_neg h] using (continuous_apply i (A := fun _ : ℕ => Bool))
private lemma toggle_twice (s : Finset ℕ) : Function.Involutive (toggle s) := by
  intro x
  funext i
  by_cases h : i ∈ s <;> simp [toggle,h]
private def toggleHomeo (s : Finset ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := toggle s
  invFun := toggle s
  left_inv := toggle_twice s
  right_inv := toggle_twice s
  continuous_toFun := toggle_cont s
  continuous_invFun := toggle_cont s

lemma finiteFlip_residual {D : Set (ℕ → Bool)} (hb : BaireMeasurableSet D)
    (hn : ¬ IsMeagre D)
    (hinv : ∀ x y : ℕ → Bool, (∀ᶠ i in atTop, x i = y i) → x ∈ D → y ∈ D) :
    D ∈ residual (ℕ → Bool) := by
  obtain ⟨U,hu,he⟩ := hb.residualEq_isOpen
  have hne : U.Nonempty := by
    by_contra h
    apply hn
    change ∀ᶠ x in residual (ℕ → Bool), x ∉ D
    filter_upwards [he] with x hx
    exact fun hd => h ⟨x,Eq.mp hx hd⟩
  obtain ⟨z,hz⟩ := hne
  have hall : ∀ᶠ x in residual (ℕ → Bool), ∀ s : Finset ℕ, toggle s x ∈ U → toggle s x ∈ D := by
    apply eventually_countable_forall.mpr
    intro s
    have H := tendsto_residual_of_isOpenMap (toggleHomeo s).continuous (toggleHomeo s).isOpenMap
    exact (H.eventually he).mono fun x hx h => Eq.mpr hx h
  change ∀ᶠ x in residual (ℕ → Bool), x ∈ D
  filter_upwards [hall] with x hx
  let S := fun k : ℕ => (Finset.range k).filter (fun i => x i ≠ z i)
  have ht : Tendsto (fun k => toggle (S k) x) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk
    change z i = toggle (S k) x i
    simp only [toggle,S,Finset.mem_filter,Finset.mem_range,hk,true_and]
    cases x i <;> cases z i <;> decide
  obtain ⟨k,hk⟩ := (ht.eventually (hu.mem_nhds hz)).exists
  refine hinv _ x ?_ (hx (S k) hk)
  filter_upwards [eventually_ge_atTop k] with i hi
  simp [toggle,S,not_lt.mpr hi]
end FKHyper
