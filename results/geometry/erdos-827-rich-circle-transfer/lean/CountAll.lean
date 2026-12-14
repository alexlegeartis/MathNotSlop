import Mass

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}
variable (p : Fin n → Point) (inj : Function.Injective p)
    (noncol : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card≤3)

include inj noncol noFour in
theorem stock_count : (sixEdges p).card≤2*n^5 := by
  simpa [edgesThrough] using sixEdges_codeg p inj noncol noFour ∅ (by simp)

include inj noncol noFour in
theorem pair_count (i : ℕ) (hi : i<6) :
    (intersectStock (sixEdges p) i).card≤
      ((2:ℕ)*((6:ℕ).choose i)*6^i*2)*(n^5*n^(5-i)) := by
  apply (intersectStock_bound (sixEdges p) i (6^i*2*n^(5-i)) (sixEdges_card p) _).trans
  · calc
      _ ≤ (2*n^5) * ((6:ℕ).choose i*(6^i*2*n^(5-i))) :=
        Nat.mul_le_mul_right _ (stock_count p inj noncol noFour)
      _ = _ := by ring
  · intro S hS
    simpa [hS] using sixEdges_codeg p inj noncol noFour S (by simpa [hS] using hi)

include inj noncol noFour in
theorem one_degree (x : Fin n) : (edgesThrough (sixEdges p) {x}).card≤12*n^4 := by
  simpa using sixEdges_codeg p inj noncol noFour {x} (by simp)

include inj noncol noFour in
theorem two_degree (x y : Fin n) (h : x≠y) :
    (edgesThrough (sixEdges p) {x,y}).card≤72*n^3 := by
  have hc : ({x,y} : Finset (Fin n)).card=2 := by simp [h]
  simpa [hc] using sixEdges_codeg p inj noncol noFour {x,y} (by simp [hc])

include inj noncol noFour in
theorem tri_count : (triSupports (sixEdges p)).card≤373248*n^12 := by
  apply (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans _)
  apply (close3_bound (sixEdges p) (12*n^4) (72*n^3) (sixEdges_card p)
    (one_degree p inj noncol noFour) (two_degree p inj noncol noFour)).trans
  calc
    _ ≤ (2*n^5)*(6*(12*n^4))*(36*(72*n^3)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (stock_count p inj noncol noFour))
    _ = _ := by ring

include inj noncol noFour in
theorem quad_count : (quadSupports (sixEdges p)).card≤26873856*n^16 := by
  apply (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans _)
  apply (close4_bound (sixEdges p) (12*n^4) (72*n^3) (sixEdges_card p)
    (one_degree p inj noncol noFour) (two_degree p inj noncol noFour)).trans
  calc
    _ ≤ (2*n^5)*(6*(12*n^4))*(6*(12*n^4))*(36*(72*n^3)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (stock_count p inj noncol noFour)))
    _ = _ := by ring

theorem weighted_count {t : ℝ} (ht : 1≤t) (hn : 0<n) (hnt : (n:ℝ)=t^200)
    {T : Edges (Fin n)} {C k j : ℕ} (hT : T.card≤C*n^k)
    (hs : ∀ S ∈ T, (S : Finset (Fin n)).card=j)
    (hi : (k,j) ∈ ([(3,4),(4,5),(8,10),(7,9),(6,8),(5,7),(12,15),(16,20)] : List (ℕ×ℕ))) :
    mass ((t⁻¹)^158) T≤(C:ℝ)*t^40 := by
  rw [mass_uniform _ _ _ hs]
  have h : (T.card:ℝ)≤(C:ℝ)*(n:ℝ)^k := by exact_mod_cast hT
  rw [hnt] at h
  have h0 : 0≤t := by linarith
  calc
    _ ≤ (C:ℝ)*(t^200)^k*((t⁻¹)^158)^j :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (C:ℝ)*((t^200)^k*((t⁻¹)^158)^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_bad_exponents ht k j hi) (by positivity)

#print axioms pair_count
#print axioms quad_count
#print axioms weighted_count
end
end OSP.Erdos827
