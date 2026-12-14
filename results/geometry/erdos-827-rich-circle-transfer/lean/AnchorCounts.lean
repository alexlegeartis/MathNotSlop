import ActualRadius
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

def roleUnion (x : Fin 6 → Fin n) : Finset (Fin n) := Finset.univ.image x

theorem anchored_tuples
    (p : Fin n → Point) (inj : Function.Injective p)
    (noncol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → detTriangle (p i) (p j) (p k) ≠ 0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card ≤ 3)
    (S : Finset (Fin 6 → Fin n)) (H : ∀ x ∈ S, hasDisjointRadiusCollision (actualRadiusSq p) x)
    (B : Finset (Fin n)) (hB : B.card < 6)
    (seen : ∀ x ∈ S, B ⊆ roleUnion x) :
    S.card ≤ 6^B.card * 2*n^(5-B.card) := by
  classical
  let U := (Finset.univ : Finset ((↑B : Type) → Fin 6))
  let T (f : ↑B → Fin 6) := S.filter (fun x => ∀ v : ↑B, x (f v) = (v : Fin n))
  have hCover : S ⊆ U.biUnion T := by
    intro x hx
    have h (v : ↑B) : ∃ i : Fin 6, x i = v := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (seen x hx v.2)
      exact ⟨i,hi⟩
    choose f hf using h
    exact Finset.mem_biUnion.mpr ⟨f, by simp [U], Finset.mem_filter.mpr ⟨hx,hf⟩⟩
  have hFib (f : ↑B → Fin 6) : (T f).card ≤ 2*n^(5-B.card) := by
    by_cases ht : (T f).Nonempty
    · obtain ⟨x,hx⟩ := ht
      have HX := (Finset.mem_filter.mp hx).2
      have hf : Function.Injective f := by
        intro v w he
        apply Subtype.ext
        rw [← HX v,← HX w,he]
      let I := (Finset.univ : Finset ↑B).image f
      have hI : I.card = B.card := by
        dsimp [I]
        rw [Finset.card_image_of_injective _ hf]
        simp
      have ex : ∃ k : Fin 6, k ∉ I := by
        by_contra! hh
        have hEU : I = Finset.univ := Finset.eq_univ_of_forall hh
        rw [hEU,Finset.card_univ,Fintype.card_fin] at hI
        omega
      obtain ⟨k,hk⟩ := ex
      have fixed : ∀ y ∈ T f, ∀ i ∈ I, y i = x i := by
        intro y hy i hi
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
        exact ((Finset.mem_filter.mp hy).2 v).trans (HX v).symm
      have h := concrete_geometric_six_roles p inj noncol noFour (T f)
        (fun y hy => H y (Finset.mem_filter.mp hy).1) I k hk x fixed
      rw [hI,show 6-(B.card+1)=5-B.card by omega] at h
      exact h
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty]
      exact Nat.zero_le _
  calc
    S.card ≤ (U.biUnion T).card := Finset.card_le_card hCover
    _ ≤ ∑ f ∈ U, (T f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ U, 2*n^(5-B.card) := Finset.sum_le_sum fun f _ => hFib f
    _ = _ := by simp [U,Nat.mul_assoc]

#print axioms anchored_tuples
end
end OSP.Erdos827

namespace OSP.Erdos827
noncomputable section
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def edgesThrough (E : Finset (Finset V)) (S : Finset V) :=
  E.filter (fun F => S ⊆ F)

def nearEdges (E : Finset (Finset V)) (F : Finset V) (i : ℕ) :=
  E.filter (fun G => i ≤ (F∩G).card)

theorem neighboring_edges_bound (E : Finset (Finset V)) (F : Finset V) (i M : ℕ)
    (codeg : ∀ S : Finset V, S.card = i → (edgesThrough E S).card ≤ M) :
    (nearEdges E F i).card ≤ F.card.choose i * M := by
  classical
  let T := F.powersetCard i
  have hs : nearEdges E F i ⊆ T.biUnion (edgesThrough E) := by
    intro G hG
    obtain ⟨hm,hcount⟩ := Finset.mem_filter.mp hG
    obtain ⟨S,hS,hC⟩ := Finset.exists_subset_card_eq hcount
    refine Finset.mem_biUnion.mpr ⟨S,?_,?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨hS.trans Finset.inter_subset_left,hC⟩
    · exact Finset.mem_filter.mpr ⟨hm,hS.trans Finset.inter_subset_right⟩
  calc
    _ ≤ (T.biUnion (edgesThrough E)).card := Finset.card_le_card hs
    _ ≤ ∑ S ∈ T, (edgesThrough E S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ T, M := Finset.sum_le_sum (fun S hS => codeg S (Finset.mem_powersetCard.mp hS).2)
    _ = _ := by simp [T,Finset.card_powersetCard]

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem bounded_extensions (A : Finset α) (S : Finset (α × β)) (K : ℕ)
    (base : ∀ p ∈ S, p.1 ∈ A)
    (fiber : ∀ a ∈ A, (S.filter (fun p => p.1 = a)).card ≤ K) :
    S.card ≤ A.card*K := by
  calc
    S.card = ∑ a ∈ A, (S.filter (fun p => p.1 = a)).card :=
      Finset.card_eq_sum_card_fiberwise base
    _ ≤ ∑ _a ∈ A, K := Finset.sum_le_sum fiber
    _ = _ := by simp

theorem overlapping_pairs_bound (E : Finset (Finset V)) (i M : ℕ)
    (uniform : ∀ F ∈ E, F.card=6)
    (codeg : ∀ S : Finset V, S.card = i → (edgesThrough E S).card ≤ M) :
    ((E ×ˢ E).filter (fun FG => i ≤ (FG.1∩FG.2).card)).card ≤
      E.card * ((6:ℕ).choose i * M) := by
  classical
  let S := (E ×ˢ E).filter (fun FG => i ≤ (FG.1∩FG.2).card)
  apply bounded_extensions E S _ (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  intro F hF
  have hh : (S.filter (fun p => p.1 = F)).card ≤ (nearEdges E F i).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      have H := Finset.mem_filter.mp hp
      have H' := Finset.mem_filter.mp H.1
      apply Finset.mem_filter.mpr
      exact ⟨(Finset.mem_product.mp H'.1).2, H.2 ▸ H'.2⟩
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
  exact hh.trans (by simpa [uniform F hF] using neighboring_edges_bound E F i M codeg)

#print axioms overlapping_pairs_bound
end
end OSP.Erdos827
