import Obstruction
import Mathlib.Topology.Metrizable.Basic

open Set Filter TopologicalSpace
open scoped Topology
namespace ADM
universe u
variable {X : Type u} [TopologicalSpace X]

lemma cset_isClosed {A : Set X} (h : IsCSet A) : IsClosed A := by
  obtain ⟨ℱ,hℱ,rfl⟩ := (cset_iff_intersection A).mp h
  exact isClosed_sInter fun D hD => (hℱ D hD).isClosed

/-- The countable closed tail also has the properties in Lipham's separate
question; this applies in every space in the obstruction theorem. -/
lemma Escape.tail_closed (e : Escape X) (hsep : ClopenSeparated X) : IsClosed (range e.points) := by
  rw [e.tail_eq_diff]
  exact (cset_isClosed (e.A_isCSet hsep)).sdiff e.open_U

lemma azd_separated [T1Space X] (h : IsAZD X) : ClopenSeparated X := by
  intro p q hpq
  have hU : ({q}:Set X)ᶜ ∈ 𝓝 p := (isClosed_singleton.isOpen_compl).mem_nhds (by simpa using hpq)
  obtain ⟨A,hC,hA,hsub⟩ := h p _ hU
  have hpA := mem_of_mem_nhds hA
  have hqA : q ∉ A := by
    intro hq
    exact (hsub hq) (mem_singleton q)
  obtain ⟨D,hD,hAD,hqD⟩ := hC q hqA
  exact ⟨D,hD,hAD hpA,hqD⟩

/-- Question 5.3 (Abry–Dijkstra–van Mill, 2005, p.8), also Abry 2007,
Question 2.5.3. The negative answer uses no external typed premise. -/
theorem question53_negative (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] : ¬ (¬IsAZD X ∧ RetractClasses X) := by
  rintro ⟨hn,hclasses⟩
  exact hn (classes_imply_AZD hclasses)

/-- Explicit existential formulation over separable metrizable spaces. -/
theorem question_5_3 : ¬ ∃ (X : Type u) (t : TopologicalSpace X),
    @SeparableSpace X t ∧ @MetrizableSpace X t ∧ ¬ @IsAZD X t ∧ @RetractClasses X t := by
  rintro ⟨X,t,hs,hm,hn,hclasses⟩
  letI : TopologicalSpace X := t
  letI : SeparableSpace X := hs
  letI : MetrizableSpace X := hm
  exact hn (classes_imply_AZD hclasses)

/-- Full characterization. The only external input is the established
forward implication from Abry–Dijkstra–van Mill 2005 Theorem 2.4 (p.3),
attributed there to Dijkstra–van Mill. The converse and the retract-to-C-set
implication are proved above. -/
theorem retract_characterization (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X]
    (hForward : IsAZD X → ∀ A : Set X, A.Nonempty → IsCSet A → IsRetract A) :
    IsAZD X ↔ RetractClasses X := by
  constructor
  · intro h A hne
    exact ⟨hForward h A hne,retract_isCSet (azd_separated h)⟩
  · exact classes_imply_AZD

#print axioms cset_isClosed
#print axioms Escape.tail_closed
#print axioms azd_separated
#print axioms question53_negative
#print axioms question_5_3
#print axioms retract_characterization
end ADM
