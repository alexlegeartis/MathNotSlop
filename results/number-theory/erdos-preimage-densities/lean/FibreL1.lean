import DensityNormalizes

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

theorem fibre_l1_pointwise (s : Finset ℕ) (f g : ℕ → ℕ) (y : ℕ) :
    |((fibre s f y).card : ℝ)-((fibre s g y).card : ℝ)| ≤
      ((fibre (changed s f g) f y).card : ℝ)+((fibre (changed s f g) g y).card : ℝ) := by
  let C := changed s f g
  let U := s \ C
  have H (h : ℕ → ℕ) : (fibre s h y).card=(fibre U h y).card+(fibre C h y).card := by
    have hc : C ⊆ s := Finset.filter_subset _ _
    have hl : U ∪ C = s := Finset.sdiff_union_of_subset hc
    have hd : Disjoint U C := Finset.sdiff_disjoint
    unfold fibre
    nth_rw 1 [←hl,Finset.filter_union]
    apply Finset.card_union_of_disjoint
    exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have he : fibre U f y=fibre U g y := by
    apply Finset.filter_congr
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have E : f x=g x := by
      by_contra hn
      exact hh.2 (Finset.mem_filter.mpr ⟨hh.1,hn⟩)
    rw [E]
  rw [H f,H g,he]
  push_cast
  have hl : (0:ℝ)≤(fibre C f y).card := by positivity
  have hr : (0:ℝ)≤(fibre C g y).card := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem fibre_l1_sum (s t : Finset ℕ) (f g : ℕ → ℕ) :
    (∑ y∈t, |((fibre s f y).card : ℝ)-((fibre s g y).card : ℝ)|) ≤
      2*((changed s f g).card : ℝ) := by
  let C := changed s f g
  have hf : (∑ y∈t, ((fibre C f y).card : ℝ)) ≤ (C.card:ℝ) := by
    exact_mod_cast finite_fibre_mass C t f
  have hg : (∑ y∈t, ((fibre C g y).card : ℝ)) ≤ (C.card:ℝ) := by
    exact_mod_cast finite_fibre_mass C t g
  have hw := Finset.sum_le_sum (s:=t) (fun y _ => fibre_l1_pointwise s f g y)
  rw [Finset.sum_add_distrib] at hw
  linarith

theorem fibre_cut_bounded (D N y : ℕ) (hD : 0<D) :
    (fibre (Finset.range N) (shiftCut D) y).card≤D := by
  calc
    _ ≤ (Finset.range D).card := by
      apply Finset.card_le_card_of_injOn (fun x => divisorProfile D (x+1)-1)
      · intro x hx
        have h := divisorProfile_bounds hD (x+1)
        change divisorProfile D (x+1)-1 ∈ Finset.range D
        exact Finset.mem_range.mpr (by omega)
      · intro x hx z hz e
        have a := (Finset.mem_filter.mp hx).2
        have b := (Finset.mem_filter.mp hz).2
        unfold shiftCut at a b
        have hx := (divisorProfile_bounds hD (x+1)).1
        have hz := (divisorProfile_bounds hD (z+1)).1
        change divisorProfile D (x+1)-1=divisorProfile D (z+1)-1 at e
        omega
    _ = D := Finset.card_range _

theorem heavy_fibre_tail (D N : ℕ) (hD : 0<D) :
    let T := (Finset.range N).image Nat.succ
    let r := fun y => (fibre (Finset.range N) shiftActual y).card
    (∑ y ∈ T.filter (fun y => 2*D≤r y), (r y:ℝ)) ≤
      4*((N:ℝ)*tailWeight D) := by
  intro T r
  let q := fun y => (fibre (Finset.range N) (shiftCut D) y).card
  have ha (y : ℕ) (hy : 2*D≤r y) : (r y:ℝ) ≤ 2*|(r y:ℝ)-q y| := by
    have H := fibre_cut_bounded D N y hD
    have hc : (q y:ℝ) ≤ D := by exact_mod_cast H
    have hh : 2*(D:ℝ)≤r y := by exact_mod_cast hy
    exact le_trans (show (r y:ℝ) ≤ 2*((r y:ℝ)-q y) by linarith)
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hs := Finset.sum_le_sum (s:=T.filter (fun y => 2*D≤r y))
    (fun y hy => ha y (Finset.mem_filter.mp hy).2)
  rw [←Finset.mul_sum] at hs
  have ht : (∑ y ∈ T.filter (fun y => 2*D≤r y), |(r y:ℝ)-q y|) ≤
      ∑ y∈T, |(r y:ℝ)-q y| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hw := fibre_l1_sum (Finset.range N) T shiftActual (shiftCut D)
  change (∑ y∈T, |(r y:ℝ)-q y|) ≤ _ at hw
  have hc : ((changed (Finset.range N) shiftActual (shiftCut D)).card : ℝ) ≤
      (N:ℝ)*tailWeight D := by
    simpa [changed,shiftActual,shiftCut,Nat.add_left_cancel_iff] using count_tail_le D N
  linarith

#print axioms heavy_fibre_tail
end ErdosMultiplicity
