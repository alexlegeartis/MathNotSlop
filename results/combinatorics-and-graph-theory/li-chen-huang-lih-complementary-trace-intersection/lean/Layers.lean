import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
open Finset
namespace Trace
abbrev Layer (n k : ℕ) := {u : Finset (Fin n) // u.card = k}
variable {n k l : ℕ}
theorem layer_card : Fintype.card (Layer n k) = n.choose k := by
  classical
  let e : Layer n k ≃ (univ : Finset (Fin n)).powersetCard k := {
    toFun := fun u => ⟨u.val, mem_powersetCard.mpr ⟨subset_univ _,u.property⟩⟩
    invFun := fun u => ⟨u.val,(mem_powersetCard.mp u.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
theorem layer_ne (h : k ≤ n) : Nonempty (Layer n k) :=
  Fintype.card_pos_iff.mp (by rw [layer_card]; exact Nat.choose_pos h)
theorem card_le_n (u : Layer n k) : k ≤ n := by
  rw [← u.property]
  simpa using card_le_univ u.val
theorem disjoint_card {u v : Finset (Fin n)} (h : Disjoint u v) : u.card + v.card ≤ n := by
  rw [← card_union_of_disjoint h]
  simpa using card_le_univ (u ∪ v)
theorem disjoint_iff_compl {u v : Finset (Fin n)} : Disjoint u v ↔ u ⊆ vᶜ := by
  simp [Finset.disjoint_left, Finset.subset_iff]
theorem compl_card (u : Layer n k) : u.valᶜ.card = n-k := by
  simp [Finset.card_compl, u.property]
def compl_layer (h : k ≤ n) : Layer n k ≃ Layer n (n-k) where
  toFun u := ⟨u.valᶜ, compl_card u⟩
  invFun v := ⟨v.valᶜ, by simpa [Nat.sub_sub_self h] using compl_card v⟩
  left_inv u := Subtype.ext (compl_compl u.val)
  right_inv v := Subtype.ext (compl_compl v.val)
theorem disjoint_exists (v : Layer n k) (h : l+k ≤ n) :
    ∃ u : Layer n l, Disjoint u.val v.val := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (s := v.valᶜ) (n := l) (by rw [compl_card v]; omega)
  exact ⟨⟨u,hc⟩,disjoint_iff_compl.mpr hu⟩
theorem disjoint_eq_compl {u v : Finset (Fin n)} (h : Disjoint u v) (hc : u.card + v.card = n) :
    u = vᶜ := by
  apply eq_of_subset_of_card_le (disjoint_iff_compl.mp h)
  simp [Finset.card_compl]; omega
theorem compl_disjoint_iff {u v : Layer n k} : Disjoint u.valᶜ v.val ↔ u=v := by
  constructor
  · intro h
    apply Subtype.ext
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · simpa using disjoint_iff_compl.mp h.symm
    · simp [u.property,v.property]
  · rintro rfl
    exact disjoint_compl_left
def star (i : Fin n) : Finset (Layer n k) := univ.filter (fun u => i ∈ u.val)
@[simp] theorem mem_star (i : Fin n) (u : Layer n k) : u ∈ star i ↔ i ∈ u.val := by simp [star]
theorem star_count (i : Fin n) (hk : 0 < k) : (star (k:=k) i).card = (n-1).choose (k-1) := by
  classical
  let E := ({i}ᶜ : Finset (Fin n)).powersetCard (k-1)
  have hc : (star (k:=k) i).card = E.card := by
    refine card_bij (fun u _ => u.val.erase i) ?_ ?_ ?_
    · intro u hu
      have hi := (mem_star i u).mp hu
      simp only [E,mem_powersetCard,card_erase_of_mem hi,u.property,and_true]
      intro x hx
      simp only [mem_compl,mem_singleton]
      exact (mem_erase.mp hx).1
    · intro u hu v hv he
      apply Subtype.ext
      rw [← insert_erase ((mem_star i u).mp hu), ← insert_erase ((mem_star i v).mp hv), he]
    · intro v hv
      have h := mem_powersetCard.mp hv
      have hi : i ∉ v := fun hi => by simpa using h.1 hi
      let u : Layer n k := ⟨insert i v, by rw [card_insert_of_notMem hi,h.2]; omega⟩
      exact ⟨u,(mem_star i u).mpr (mem_insert_self _ _),by simp [u,hi]⟩
  rw [hc, card_powersetCard, Finset.card_compl,card_singleton,Fintype.card_fin]
theorem star_fraction (i : Fin n) (hk : 0 < k) :
    (n:ℝ) * (star (k:=k) i).card = (k:ℝ) * Fintype.card (Layer n k) := by
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk] at h
  rw [star_count _ hk, layer_card]
  exact_mod_cast h.trans (Nat.mul_comm _ _)
end Trace
