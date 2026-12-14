import Delete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {V C D : Type*} [Fintype V] [DecidableEq V]

theorem expected_sample_card (p : ℝ) :
    (∑ ω : V→Bool, weight p ω*((sample ω).card:ℝ)) = (Fintype.card V:ℝ)*p := by
  have h (ω : V→Bool) :
      present (sample ω) (Finset.univ : Finset V) (fun i => {i}) = (sample ω).card := by
    unfold present
    congr 1
    ext i
    simp [sample]
  simpa only [h,Finset.card_singleton,pow_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    using expected_present p (Finset.univ : Finset V) (fun i => {i})

set_option maxHeartbeats 700000 in
theorem one_score_thinning (p lam L : ℝ) (h0 : 0≤p) (h1 : p≤1)
    (hlam : 0≤lam) (hL : 0≤L)
    (bad : Finset C) (b : C → Finset V)
    (stock : Finset D) (q : D → Finset V)
    (hb : ∀ c ∈ bad, (b c).Nonempty)
    (budget : L ≤ (Fintype.card V:ℝ)*p -
      (∑ c ∈ bad,p^(b c).card) - lam*(∑ d ∈ stock,p^(q d).card)) :
    ∃ Z : Finset V, L≤(Z.card:ℝ) ∧ (∀ c ∈ bad, ¬b c⊆Z) ∧
      lam*(present Z stock q : ℝ) ≤ (Z.card:ℝ)-L := by
  classical
  let f (ω : V→Bool) : ℝ :=
    ((sample ω).card:ℝ) - present (sample ω) bad b -
      lam*present (sample ω) stock q
  have hE : (∑ ω : V→Bool,weight p ω*f ω) =
      (Fintype.card V:ℝ)*p - (∑ c ∈ bad,p^(b c).card) -
        lam*(∑ d ∈ stock,p^(q d).card) := by
    have h (ω : V→Bool) :
      weight p ω*f ω =
        weight p ω*((sample ω).card:ℝ) -
        weight p ω*present (sample ω) bad b -
        lam*(weight p ω*present (sample ω) stock q) := by
      dsimp [f]
      ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      expected_sample_card,expected_present,expected_present]
  obtain ⟨ω,hω⟩ := weighted_select p h0 h1 f L (hE.symm ▸ budget)
  obtain ⟨Z,hZ,hbad,hsize⟩ := delete_present_conflicts bad b hb (sample ω)
  have hs : ((sample ω).card:ℝ) ≤ (Z.card:ℝ)+present (sample ω) bad b := by
    exact_mod_cast hsize
  have hp : present Z stock q≤present (sample ω) stock q :=
    Finset.card_le_card (by
      intro m hm
      obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hmem,hq.trans hZ⟩)
  have hpr : (present Z stock q : ℝ) ≤ (present (sample ω) stock q : ℝ) := by exact_mod_cast hp
  have hmono := mul_le_mul_of_nonneg_left hpr hlam
  have hlam0 : 0≤lam*(present (sample ω) stock q : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
  dsimp [f] at hω
  exact ⟨Z, by linarith only [hs,hω,hlam0], hbad, by linarith only [hs,hω,hmono]⟩

#print axioms one_score_thinning
end
end OSP.Erdos827
