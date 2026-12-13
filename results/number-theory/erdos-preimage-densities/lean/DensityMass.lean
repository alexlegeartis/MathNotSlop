import SquarefreeCollision

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

theorem original_fibre_sum_le (N : ℕ) :
    (∑ y ∈ Finset.range N, (preimages (y+1)).card) ≤ N := by
  let T := (Finset.range N).image Nat.succ
  have H := finite_fibre_mass (Finset.range N) T shiftActual
  rw [Finset.card_range] at H
  refine le_trans (le_of_eq ?_) H
  rw [show (∑ y ∈ T, (fibre (Finset.range N) shiftActual y).card) =
      ∑ y ∈ Finset.range N, (fibre (Finset.range N) shiftActual y.succ).card by
      exact Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
  apply Finset.sum_congr rfl
  intro y hy
  exact preimages_card_fibre (by have := Finset.mem_range.mp hy;omega)

theorem finite_low_levels (K N : ℕ) :
    let b := ((Finset.range N).filter (fun y => K≤(preimages (y+1)).card)).card
    let a := (∑ k ∈ Finset.range K, ((Finset.range N).filter (fun y => (preimages (y+1)).card=k)).card)
    a+b=N ∧ K*b≤N := by
  let T := Finset.range N
  let r := fun y => (preimages (y+1)).card
  let L := T.filter (fun y => r y<K)
  let U := T.filter (fun y => K≤r y)
  have he : L.card+U.card=N := by
    calc
      _ = T.card := by
        symm
        simpa [L,U,not_lt] using (Finset.card_filter_add_card_filter_not (s:=T) (p:=fun y => r y<K)).symm
      _ = _ := Finset.card_range _
  have hx : L.card = ∑ k ∈ Finset.range K, (T.filter (fun y => r y=k)).card := by
    have H := Finset.card_eq_sum_card_fiberwise (s:=L) (t:=Finset.range K)
      (f:=r) (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
    rw [H]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ext y
    simp only [L,Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,_⟩,b⟩
      exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,(by rw [b]; exact Finset.mem_range.mp hk)⟩,b⟩
  have hv : K*U.card≤N := by
    have h₁ : ∑ y∈U,K ≤ ∑ y∈U,r y :=
      Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
    have h₂ : (∑ y∈U,r y)≤∑ y∈T,r y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hn : (∑ y∈T,r y)≤N := original_fibre_sum_le N
    simpa [Nat.mul_comm] using h₁.trans (h₂.trans hn)
  change (∑ k ∈ Finset.range K, (T.filter (fun y => r y=k)).card)+U.card=N ∧ K*U.card≤N
  rw [←hx]
  exact ⟨he,hv⟩

#print axioms finite_low_levels
end ErdosMultiplicity
