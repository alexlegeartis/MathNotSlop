import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Topology.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
namespace Marker
abbrev Row := Σ m : ℕ, Fin m → ℕ
variable {X : Type*} (G : ℕ → Set X) (C : ℕ → ℕ → Set X)
def miss (r : Row) : Set X := ⋂ i : Fin r.1, C i.val (r.2 i)
variable (part : ∀ i x, (x ∉ G i ↔ ∃ k, x ∈ C i k))
  (uniq : ∀ i x k l, x ∈ C i k → x ∈ C i l → k = l)
include part in
lemma fails {x : X} {r : Row} (h : x ∈ miss C r) (j : ℕ) (hj : j < r.1) : x ∉ G j :=
  (part j x).mpr ⟨r.2 ⟨j,hj⟩,Set.mem_iInter.mp h ⟨j,hj⟩⟩
include uniq in
lemma inj (x : X) : Set.InjOn Sigma.fst {r : Row | x ∈ miss C r} := by
  rintro ⟨m,k⟩ hk ⟨n,l⟩ hl (e : m = n)
  subst n
  have eq : k = l := funext fun i => uniq i.val x (k i) (l i)
    (Set.mem_iInter.mp (show x ∈ miss C ⟨m,k⟩ from hk) i)
    (Set.mem_iInter.mp (show x ∈ miss C ⟨m,l⟩ from hl) i)
  rw [eq]
include part uniq in
lemma finite_iff (x : X) : {r : Row | x ∈ miss C r}.Finite ↔ ∃ i, x ∈ G i := by
  constructor
  · intro h
    by_contra hn
    have hh : ∀ i, ∃ k, x ∈ C i k := fun i => (part i x).mp (fun hi => hn ⟨i,hi⟩)
    choose k hk using hh
    have hs : Set.univ ⊆ Sigma.fst '' {r : Row | x ∈ miss C r} := by
      intro m _
      exact ⟨⟨m,fun i => k i.val⟩,Set.mem_iInter.mpr (fun i => hk i.val),rfl⟩
    exact Set.infinite_univ ((h.image Sigma.fst).subset hs)
  · rintro ⟨i,hi⟩
    apply Set.Finite.of_finite_image _ (inj C uniq x)
    apply (Set.finite_Iic i).subset
    rintro _ ⟨r,hr,rfl⟩
    exact le_of_not_gt (fun h => fails G C part hr i h hi)
end Marker
