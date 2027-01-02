import Grid
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
abbrev Homeomorph.toContinuousMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (g : A ≃ₜ B) : C(A,B) := g
namespace NearIso
open Set Filter Topology
instance : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
def NearHomeo {Y : Type*} [MetricSpace Y] [CompactSpace Y] (p : C(Y,Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Y ≃ₜ Y, dist g.toContinuousMap p < ε
def ContinuousHomeoPath {Y : Type*} [MetricSpace Y] [CompactSpace Y] (g : I → Y ≃ₜ Y) : Prop :=
  Continuous (fun t => (g t).toContinuousMap)
lemma const_of_isolated {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (p : I → Y) (hp : Continuous p) (h : ∀ t, IsOpen ({p t} : Set Y)) :
    ∀ t, p t = p t0 := by
  let A := p ⁻¹' ({p t0} : Set Y)
  have hc : IsClopen A := ⟨isClosed_singleton.preimage hp,(h t0).preimage hp⟩
  have E := hc.eq_univ ⟨t0,rfl⟩
  intro t
  have ht : t ∈ A := E ▸ (mem_univ t)
  exact ht
lemma homeo_iso {Y : Type*} [TopologicalSpace Y] (g : Y ≃ₜ Y) (x : Y)
    (hx : IsOpen ({x} : Set Y)) : IsOpen ({g x} : Set Y) := by
  rw [← Set.image_singleton]
  exact g.isOpenMap _ hx
lemma base_obstruction (g : I → X ≃ₜ X) (hg : ContinuousHomeoPath g) :
    ∃ t, 1/2 ≤ dist ((g t).toContinuousMap) (f t) := by
  let p : I → X := fun t => g t (z 0)
  have hp : Continuous p := (continuous_eval_const (F:=C(X,X)) (z 0)).comp hg
  have hc := const_of_isolated p hp (fun t => homeo_iso (g t) _ (z_iso 0))
  by_contra! H
  have e0 := (ContinuousMap.dist_apply_le_dist (f:=(g t0).toContinuousMap) (g:=f t0) (z 0)).trans_lt (H t0)
  have e1 := (ContinuousMap.dist_apply_le_dist (f:=(g t1).toContinuousMap) (g:=f t1) (z 0)).trans_lt (H t1)
  change dist (p t0) (move t0 (z 0)) < 1/2 at e0
  change dist (p t1) (move t1 (z 0)) < 1/2 at e1
  rw [move_zero] at e0
  rw [move_zero,hc t1] at e1
  have b : dist (base t0) (base t1) = 1 := by rw [base_dist]; norm_num [t0,t1,Subtype.dist_eq,Real.dist_eq]
  have E := dist_triangle (base t0) (p t0) (base t1)
  rw [b,dist_comm (base t0) (p t0)] at E
  linarith
end NearIso
