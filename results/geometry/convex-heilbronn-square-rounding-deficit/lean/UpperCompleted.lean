import PolyConvex
namespace OSP.HeilbronnRounding

def CounterclockwiseEdges {n : ℕ} [NeZero n] (v : Fin n→ℝ×ℝ) : Prop :=
  ∀ i j, j≠i → j≠i+1 → 0<cross (difference (v (i+1)) (v i)) (difference (v j) (v i))

noncomputable def triangleArea (u v w : ℝ×ℝ) : ℝ := |cross (difference v u) (difference w u)|/2

/-- Trela, arXiv:2611.33233, Lemma 2.1, for extreme vertices in CCW boundary order. -/
def TrelaEarMinimum : Prop :=
  ∀ n : ℕ, ∀ (_ : NeZero n), ∀ (v : Fin n→ℝ×ℝ),
    3≤n → StrictPosition v → CounterclockwiseEdges v →
    ∃ i : Fin n, ∀ j k l : Fin n, j≠k → j≠l → k≠l →
      triangleArea (v i) (v (i+1)) (v (i+1+1)) ≤ triangleArea (v j) (v k) (v l)

theorem ear_area_eq {n : ℕ} [NeZero n] (v : Fin n→ℝ×ℝ) (i : Fin n) :
    triangleArea (v i) (v (i+1)) (v (i+1+1)) =
      |cross (difference (v (i+1)) (v i)) (difference (v (i+1+1)) (v (i+1)))|/2 := by
  unfold triangleArea
  congr 2
  unfold difference cross
  simp
  ring

theorem unit_square_strict_grid_with_ears (n : ℕ) (hn : 16≤n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ v : Fin n→ℝ×ℝ, (∀ i, (v i).1∈Set.Icc 0 1 ∧ (v i).2∈Set.Icc 0 1) ∧
      StrictPosition v ∧
      CounterclockwiseEdges v ∧
      (∀ i, 32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2 ≤
        cross (difference (v (i+1)) (v i)) (difference (v ((i+1)+1)) (v (i+1)))/2) := by
  letI : NeZero n := ⟨by omega⟩
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let Δ : ℝ := 4/(n:ℝ)
  let B : ℝ := (n:ℝ)/4+28*Δ
  have hB : 0<B := by dsimp [B,Δ]; positivity
  obtain ⟨L,hl,hx,hy,hears,hsx,hsy⟩ := exact_grid_chain n hn
  let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
  obtain ⟨a,b,hab⟩ := translate_into_square e B hB hx hy
    (by dsimp [e,B,Δ]; linarith only [hsx]) (by dsimp [e,B,Δ]; linarith only [hsy])
  obtain ⟨left, exposed⟩ := edge_support_exposed hn L (fun i=>zero_lt_one.trans_le (hl i)) hx hy
  refine ⟨fun i=>scaleVert B a b (gridVertex n e i),hab,
    scaled_exposed _ B a b hB exposed,?_,?_⟩
  · intro i j h₁ h₂
    rw [scaled_cross _ _ _ _ _ _ _ hB.ne', vertex_edge (by omega) e hx hy]
    exact div_pos (left i j h₁ h₂) (by positivity)
  · intro i
    rw [scaled_cross _ _ _ _ _ _ _ hB.ne',vertex_edge (by omega) e hx hy i,
      vertex_edge (by omega) e hx hy (i+1)]
    have H : cross (e i) (e (i+1)) = L i*L (i+1)*cross (gridDir n i) (gridDir n (i+1)) := by
      dsimp [e,cross]
      ring
    rw [H]
    have E : 32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2 = Δ/B^2/2 := by
      dsimp [B,Δ]
      have K : (1+(448:ℝ)/(n:ℝ)^2) ≠ 0 := by positivity
      field_simp [hp.ne',K]
      <;> ring
    rw [E]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hears i) (by positivity)) (by norm_num)


theorem grid_lower_bound_from_trela (Trela_lem_2_1 : TrelaEarMinimum) (n : ℕ) (hn : 16≤n) :
    ∃ v : Fin n→ℝ×ℝ, StrictPosition v ∧
      (∀ i, (v i).1∈Set.Icc 0 1 ∧ (v i).2∈Set.Icc 0 1) ∧
      ∀ i j k, i≠j → i≠k → j≠k →
        32/(n:ℝ)^3*(1+448/(n:ℝ)^2)⁻¹^2 ≤ triangleArea (v i) (v j) (v k) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨v,hv,hS,hC,hE⟩ := unit_square_strict_grid_with_ears n hn
  obtain ⟨e,he⟩ := Trela_lem_2_1 n inferInstance v (by omega) hS hC
  refine ⟨v,hS,hv,fun i j k hij hik hjk => ?_⟩
  have A := he i j k hij hik hjk
  rw [ear_area_eq] at A
  exact (hE e).trans ((div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)).trans A)

#print axioms unit_square_strict_grid_with_ears
#print axioms grid_lower_bound_from_trela
end OSP.HeilbronnRounding
