import Local
namespace Honey
noncomputable section
def revTable : Fin 19 → Fin 6 → LocalEdge := ![
  ![(4,3),(1,4),(0,2),(0,3),(0,4),(3,2)],
  ![(5,3),(2,4),(1,2),(1,3),(0,1),(4,2)],
  ![(6,3),(2,1),(2,2),(2,3),(1,1),(5,2)],
  ![(8,3),(4,4),(0,5),(3,3),(3,4),(7,2)],
  ![(9,3),(5,4),(1,5),(0,0),(3,1),(8,2)],
  ![(10,3),(6,4),(2,5),(1,0),(4,1),(9,2)],
  ![(11,3),(6,1),(6,2),(2,0),(5,1),(10,2)],
  ![(12,3),(8,4),(3,5),(7,3),(7,4),(7,5)],
  ![(13,3),(9,4),(4,5),(3,0),(7,1),(12,2)],
  ![(14,3),(10,4),(5,5),(4,0),(8,1),(13,2)],
  ![(15,3),(11,4),(6,5),(5,0),(9,1),(14,2)],
  ![(11,0),(11,1),(11,2),(6,0),(10,1),(15,2)],
  ![(16,3),(13,4),(8,5),(7,0),(12,4),(12,5)],
  ![(17,3),(14,4),(9,5),(8,0),(12,1),(16,2)],
  ![(18,3),(15,4),(10,5),(9,0),(13,1),(17,2)],
  ![(15,0),(15,1),(11,5),(10,0),(14,1),(18,2)],
  ![(16,0),(17,4),(13,5),(12,0),(16,4),(16,5)],
  ![(17,0),(18,4),(14,5),(13,0),(16,1),(17,5)],
  ![(18,0),(18,1),(15,5),(14,0),(17,1),(18,5)]
]
def rev (e : LocalEdge) : LocalEdge := revTable e.1 e.2
theorem rev_rev : ∀ e : LocalEdge, rev (rev e)=e := by decide +kernel
theorem rev_active : ∀ e : LocalEdge, active e → vtx₀ (rev e)=vtx₁ e ∧ vtx₁ (rev e)=vtx₀ e := by decide +kernel
theorem rev_fixed : ∀ e : LocalEdge, ¬active e → rev e=e := by decide +kernel
def revEquiv : LocalEdge ≃ LocalEdge where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev
def value (t : ℝ) (w : Move) (v : Cell) : Raw := base t v + lookup v w
def areaDiff (t : ℝ) (w : Move) (e : LocalEdge) : ℝ :=
    det (value t w (vtx₀ e)) (value t w (vtx₁ e)) -
      det (value t 0 (vtx₀ e)) (value t 0 (vtx₁ e))
theorem areaDiff_rev (t : ℝ) (w : Move) (e : LocalEdge) :
    areaDiff t w (rev e) = -areaDiff t w e := by
  by_cases h : active e
  · obtain ⟨h₀,h₁⟩ := rev_active e h
    unfold areaDiff
    rw [h₀,h₁]
    simp [det]; ring
  · have h₀ : ¬∃ m, movable m=vtx₀ e := fun h' => h (Or.inl h')
    have h₁ : ¬∃ m, movable m=vtx₁ e := fun h' => h (Or.inr h')
    simp [rev_fixed e h,areaDiff,value,lookup_zero _ _ h₀,lookup_zero _ _ h₁]
theorem total_areaDiff (t : ℝ) (w : Move) : ∑ e, areaDiff t w e=0 := by
  have E := Equiv.sum_comp revEquiv (areaDiff t w)
  change (∑ e, areaDiff t w (rev e))=∑ e, areaDiff t w e at E
  simp_rw [areaDiff_rev] at E
  rw [Finset.sum_neg_distrib] at E
  linarith
theorem total_area (t : ℝ) (w : Move) :
    (∑ i, area2 (locRaw t w i)) = ∑ i, area2 (locRaw t 0 i) := by
  have E := total_areaDiff t w
  simp only [Fintype.sum_prod_type,areaDiff,vtx₀,vtx₁,value,Finset.sum_sub_distrib] at E
  unfold area2 locRaw
  exact sub_eq_zero.mp E
theorem constraint_all_area (t : ℝ) (w : Move) (h : constraint t w=constraint t 0)
    (i : Fin 19) : fixedArea t w i := by
  have E := total_area t w
  rw [Fin.sum_univ_castSucc (fun j : Fin 19 => area2 (locRaw t w j)),
    Fin.sum_univ_castSucc (fun j : Fin 19 => area2 (locRaw t 0 j))] at E
  have E' : (∑ k : Fin 18, area2 (locRaw t w k.castSucc))=∑ k : Fin 18, area2 (locRaw t 0 k.castSucc) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact constraint_area t w h k
  rw [E'] at E
  have H := add_left_cancel E
  refine Fin.lastCases ?_ (fun k => constraint_area t w h k) i
  exact H
end
end Honey
