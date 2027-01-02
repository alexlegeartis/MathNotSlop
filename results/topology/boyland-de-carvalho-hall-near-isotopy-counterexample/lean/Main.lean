import Approx
import ConeObstruction
namespace NearIso
open Set Filter Topology
lemma move_surj (t : I) : Function.Surjective (move t) := by
  intro x
  by_cases H : x ∈ range z
  · obtain ⟨n,rfl⟩ := H
    exact ⟨z (n+1),move_succ _ _⟩
  · exact ⟨x,move_fixed _ _ H⟩
noncomputable def fPath : C(I,C(X,X)) := ⟨f,f_cont⟩
noncomputable def FPath : C(I,C(Z,Z)) := ⟨F,F_cont⟩
noncomputable def path {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (g : I → Y ≃ₜ Y) (hg : ContinuousHomeoPath g) : C(I,C(Y,Y)) :=
  ⟨fun t => (g t).toContinuousMap,hg⟩
def IsNearIsotopy {Y : Type*} [MetricSpace Y] [CompactSpace Y] (p : C(I,C(Y,Y))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : I → Y ≃ₜ Y) (hg : ContinuousHomeoPath g), dist (path g hg) p < ε
theorem base_answer :
    (∀ t, NearHomeo (fPath t)) ∧ (∀ t, Function.Surjective (fPath t)) ∧
    ∀ (g : I → X ≃ₜ X) (hg : ContinuousHomeoPath g), 1/2 ≤ dist (path g hg) fPath := by
  refine ⟨f_near,move_surj,?_⟩
  intro g hg
  obtain ⟨t,ht⟩ := base_obstruction g hg
  exact ht.trans (ContinuousMap.dist_apply_le_dist (f:=path g hg) (g:=fPath) t)
theorem cone_answer :
    (∀ t, NearHomeo (FPath t)) ∧ (∀ t, Function.Surjective (FPath t)) ∧
    ∀ (g : I → Z ≃ₜ Z) (hg : ContinuousHomeoPath g), 1/8 ≤ dist (path g hg) FPath := by
  refine ⟨fun t => cone_near _ (f_near t),?_,?_⟩
  · intro t q
    obtain ⟨⟨x,s⟩,rfl⟩ := pack_surj q
    obtain ⟨y,hy⟩ := move_surj t x
    exact ⟨pack y s,by change coneFn (f t) (pack y s) = _; rw [cone_pack]; exact congrArg (fun x=>pack x s) hy⟩
  · intro g hg
    obtain ⟨t,ht⟩ := F_obstruction g hg
    exact ht.trans (ContinuousMap.dist_apply_le_dist (f:=path g hg) (g:=FPath) t)
theorem base_notNear : ¬IsNearIsotopy fPath := by
  intro h
  obtain ⟨g,hg,e⟩ := h (1/2) (by norm_num)
  exact (not_lt_of_ge (base_answer.2.2 g hg)) e
theorem cone_notNear : ¬IsNearIsotopy FPath := by
  intro h
  obtain ⟨g,hg,e⟩ := h (1/8) (by norm_num)
  exact (not_lt_of_ge (cone_answer.2.2 g hg)) e
theorem actual_base :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (p : C(I, C(Y,Y))),
      (∀ t, NearHomeo (p t)) ∧ ¬ IsNearIsotopy p := by
  exact ⟨X,inferInstance,inferInstance,fPath,base_answer.1,base_notNear⟩
theorem actual_cone :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : PathConnectedSpace Y)
      (p : C(I, C(Y,Y))), (∀ t, NearHomeo (p t)) ∧ ¬ IsNearIsotopy p := by
  exact ⟨Z,inferInstance,inferInstance,inferInstance,FPath,cone_answer.1,cone_notNear⟩
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]
def homeoPaths266 (Y : Type*) [MetricSpace Y] [CompactSpace Y] : Set C(I,C(Y,Y)) :=
  {G | ∀ t, ∃ g : Y ≃ₜ Y, G t = g.toContinuousMap}
lemma exclude_uniform {p : C(I,C(Y,Y))} {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ g : I → Y ≃ₜ Y, ContinuousHomeoPath g →
      ∃ t, δ ≤ dist (g t).toContinuousMap (p t)) :
    p ∉ closure (homeoPaths266 Y) := by
  intro h
  obtain ⟨G,hG,hclose⟩ := Metric.mem_closure_iff.mp h δ hδ
  change ∀ t, ∃ g : Y ≃ₜ Y, G t = g.toContinuousMap at hG
  choose g e using hG
  have cg : ContinuousHomeoPath g := by
    unfold ContinuousHomeoPath
    rw [show (fun t => (g t).toContinuousMap) = ⇑G from (funext e).symm]
    exact G.continuous
  obtain ⟨t,ht⟩ := gap g cg
  rw [← e t, dist_comm] at ht
  exact hclose.not_ge (ht.trans (ContinuousMap.dist_apply_le_dist t))
theorem uniform_base :
    (∀ t, NearHomeo (f t)) ∧
    (⟨f,f_cont⟩ : C(I,C(X,X))) ∉ closure (homeoPaths266 X) :=
  ⟨f_near, exclude_uniform (δ := 1/2) (by norm_num) base_obstruction⟩
theorem uniform_cone :
    (∀ t, NearHomeo (F t)) ∧
    (⟨F,F_cont⟩ : C(I,C(Z,Z))) ∉ closure (homeoPaths266 Z) :=
  ⟨fun t => cone_near _ (f_near t), exclude_uniform (δ := 1/8) (by norm_num) F_obstruction⟩
end NearIso
#print axioms NearIso.X_compact
#print axioms NearIso.iso_iff
#print axioms NearIso.f_cont
#print axioms ConeObstruction.cycleHomeo
#print axioms NearIso.approximate
#print axioms NearIso.base_obstruction
#print axioms NearIso.Z_compact
#print axioms NearIso.path_to_tip
#print axioms NearIso.coneHomeo
#print axioms NearIso.cone_near
#print axioms ConeObstruction.no_rect
#print axioms NearIso.labels_constant
#print axioms NearIso.F_obstruction
#print axioms NearIso.base_answer
#print axioms NearIso.cone_answer
#print axioms NearIso.actual_base
#print axioms NearIso.actual_cone
#print axioms NearIso.uniform_base
#print axioms NearIso.uniform_cone
