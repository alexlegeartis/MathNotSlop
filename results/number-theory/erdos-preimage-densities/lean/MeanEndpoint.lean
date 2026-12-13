import FibreL1

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
set_option maxHeartbeats 1500000

noncomputable def empiricalMean (N : ℕ) : ℝ :=
  (∑ y∈Finset.range N, ((preimages (y+1)).card : ℝ))/N

theorem finite_mean_from_cut (D N : ℕ) (hD : 0<D) :
    (N:ℝ)-D-(N:ℝ)*tailWeight D ≤ ∑ y∈Finset.range N, ((preimages (y+1)).card : ℝ) := by
  let S := Finset.range N
  let T := S.image Nat.succ
  let U := S.filter (fun x => shiftActual x∈T)
  let V := Finset.range (N-D)
  let C := changed S shiftActual (shiftCut D)
  have hc : (C.card:ℝ) ≤ (N:ℝ)*tailWeight D := by
    simpa [C,S,changed,shiftActual,shiftCut,Nat.add_left_cancel_iff] using count_tail_le D N
  have hv : V ⊆ U ∪ C := by
    intro x hx
    by_cases h : x∈C
    · exact Finset.mem_union_right _ h
    · apply Finset.mem_union_left _
      have hv := Finset.mem_range.mp hx
      have hs : x∈S := Finset.mem_range.mpr (by omega)
      have hd : shiftActual x=shiftCut D x := by
        by_contra hn
        exact h (Finset.mem_filter.mpr ⟨hs,hn⟩)
      change x∈S.filter (fun x => shiftActual x∈T)
      refine Finset.mem_filter.mpr ⟨hs,?_⟩
      rw [hd]
      let y := shiftCut D x
      have hy : 0<y ∧ y≤N := by
        have h₀ := (divisorProfile_bounds hD (x+1)).2
        unfold y shiftCut
        omega
      refine Finset.mem_image.mpr ⟨y-1,Finset.mem_range.mpr (by omega),?_⟩
      change y-1+1=y
      omega
  have hcard := (Finset.card_le_card hv).trans (Finset.card_union_le U C)
  have hV : V.card=N-D := Finset.card_range _
  rw [hV] at hcard
  have hUC : ((N-D:ℕ):ℝ) ≤ (U.card:ℝ)+C.card := by exact_mod_cast hcard
  have hnn : (N:ℝ)-D≤((N-D:ℕ):ℝ) := by
    have ht : N ≤ (N-D)+D := by omega
    have hz : (N:ℝ) ≤ ((N-D:ℕ):ℝ)+(D:ℝ) := by exact_mod_cast ht
    linarith
  have hu : ∀ x∈U,shiftActual x∈T := fun x hx => (Finset.mem_filter.mp hx).2
  have hfiber (y : ℕ) (hy : y ∈ T) :
      U.filter (fun x => shiftActual x=y) = fibre S shiftActual y := by
    ext x
    simp only [U,fibre,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,by rwa [he]⟩,he⟩
  have hsum : U.card = ∑ y∈Finset.range N,(preimages (y+1)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hu]
    calc
      _ = ∑ y∈T,(fibre S shiftActual y).card :=
        Finset.sum_congr rfl fun y hy => congrArg Finset.card (hfiber y hy)
      _ = ∑ y∈S,(fibre S shiftActual y.succ).card :=
        Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)
      _ = _ := Finset.sum_congr rfl fun y hy =>
        (preimages_card_fibre (by have := Finset.mem_range.mp hy;omega)).symm
  have hreal : (U.card:ℝ) = ∑ y∈Finset.range N, ((preimages (y+1)).card:ℝ) := by exact_mod_cast hsum
  linarith

theorem empiricalMean_tendsto : Tendsto empiricalMean atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨D,h₀,hD⟩ : ∃ D : ℕ, 0<D ∧ tailWeight D<ε/2 := by
    have H := (Metric.tendsto_nhds.mp tailWeight_tendsto) (ε/2) (by linarith)
    obtain ⟨D,hD,hh⟩ := (eventually_ge_atTop (1:ℕ) |>.and H).exists
    exact ⟨D,by omega,lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hh)⟩
  have hd : Tendsto (fun n : ℕ => (D:ℝ)/n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),Metric.tendsto_nhds.mp hd (ε/2) (by linarith)] with N hN hR
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hm : (∑ y∈Finset.range N, ((preimages (y+1)).card : ℝ)) ≤ N := by
    exact_mod_cast original_fibre_sum_le N
  have hupper : empiricalMean N≤1 := (div_le_iff₀ hp).2 (by simpa using hm)
  have hl := (div_le_div_iff_of_pos_right hp).2 (finite_mean_from_cut D N h₀)
  rw [sub_div,sub_div,div_self hp.ne',mul_div_cancel_left₀ _ hp.ne'] at hl
  change _ ≤ empiricalMean N at hl
  have hh : (D:ℝ)/N<ε/2 :=
    lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hR)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms empiricalMean_tendsto
end ErdosMultiplicity
