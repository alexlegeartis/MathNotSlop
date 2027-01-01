import Apex
namespace CubeFacet
noncomputable section

lemma opposite13 (u : Bits) : ¬ (Mask u 1 ∧ Mask u 3) := by
  simp [Mask]

lemma opposite24 (u : Bits) : ¬ (Mask u 2 ∧ Mask u 4) := by
  simp [Mask]

lemma same_coord_of_disjoint {A : Fin 7→V} {b : Fin 7→ℝ} {M : MarkedData A b}
    {Q : PosProjectivity (FaceAt A b 0)} (R : PreData M Q)
    {i k : Fin 7} (hdisj : ∀ u, ¬ (Mask u i ∧ Mask u k))
    {j l : Fin 3} {s t : Bool}
    (hi : ∀ u, Mask u i ↔ R.f u j=s)
    (hk : ∀ u, Mask u k ↔ R.f u l=t) : j=l := by
  by_contra hne
  let v : Bits := Function.update (Function.update (fun _ : Fin 3 => false) j s) l t
  have hj : v j=s := by simp [v,Function.update_of_ne hne]
  have hl : v l=t := by simp [v]
  obtain ⟨u,hu⟩ := R.surj v
  exact hdisj u ⟨(hi u).mpr (by rw [hu,hj]),(hk u).mpr (by rw [hu,hl])⟩

lemma distinct12 {A : Fin 7→V} {b : Fin 7→ℝ} {M : MarkedData A b}
    {Q : PosProjectivity (FaceAt A b 0)} (R : PreData M Q)
    {i j : Fin 3} {s t : Bool}
    (h1 : ∀ u, Mask u 1 ↔ R.f u i=s)
    (h2 : ∀ u, Mask u 2 ↔ R.f u j=t) : i≠j := by
  intro hij
  subst j
  let w : Bits := fun _ => true
  have h11 : Mask w 1 := by decide
  have h21 : Mask w 2 := by decide
  have hst := ((h1 w).mp h11).symm.trans ((h2 w).mp h21)
  let v : Bits := ![true,false,false]
  have h10 : Mask v 1 := by decide
  have h20 : ¬ Mask v 2 := by decide
  exact h20 ((h2 v).mpr (((h1 v).mp h10).trans hst))

lemma spare_axis {i j : Fin 3} (hne : i≠j) : ∃ k : Fin 3, k≠i ∧ k≠j := by
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | decide

lemma marked_obstruction {A : Fin 7→V} {b : Fin 7→ℝ} (M : MarkedData A b) :
    ¬ ProjectiveCube (FaceAt A b 0) := by
  rintro ⟨Q₀⟩
  obtain ⟨Q⟩ := orient Q₀
  obtain ⟨R⟩ := get_pre M Q
  obtain ⟨j1,s1,hs1,h1⟩ := support_one R 1 (by unfold SideIndex; exact Or.inl rfl)
  obtain ⟨j2,s2,hs2,h2⟩ := support_one R 2 (by unfold SideIndex; exact Or.inr (Or.inl rfl))
  obtain ⟨j3,s3,hs3,h3⟩ := support_one R 3 (by unfold SideIndex; exact Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨j4,s4,hs4,h4⟩ := support_one R 4 (by unfold SideIndex; exact Or.inr (Or.inr (Or.inr rfl)))
  have h13 := same_coord_of_disjoint R opposite13 h1 h3
  have h24 := same_coord_of_disjoint R opposite24 h2 h4
  have h12 := distinct12 R h1 h2
  obtain ⟨k,hk1,hk2⟩ := spare_axis h12
  have hk3 : k≠j3 := by simpa [← h13] using hk1
  have hk4 : k≠j4 := by simpa [← h24] using hk2
  let z := Q.L (axis k)
  have hz0 : Slack A b 0 z=0 := pull_F_axis Q k
  have hoff : Eval (A 0) M.q ≠ b 0 := by
    intro he
    have hh := (M.q_active 0).mp (mem_active.mpr he)
    exact (by decide : ¬ ((0:Fin 7)=1 ∨ (0:Fin 7)=2 ∨ (0:Fin 7)=3 ∨ (0:Fin 7)=4)) hh
  have hz : z=0 := apex_kernel M.q_vertex hoff hz0 (fun i hi => by
    rcases (M.q_active i).mp hi with rfl|rfl|rfl|rfl
    · exact hs1 k hk1
    · exact hs2 k hk2
    · exact hs3 k hk3
    · exact hs4 k hk4)
  have haxis : axis k=0 := Q.inj (by change z=Q.L 0; rw [map_zero]; exact hz)
  exact axis_ne k haxis

theorem realization_obstruction (A : Fin 7→V) (b : Fin 7→ℝ)
    (H : SameMarked A b) : ¬ ProjectiveCube (FaceAt A b 0) := by
  obtain ⟨M⟩ := transfer_data H
  exact marked_obstruction M

end
end CubeFacet
