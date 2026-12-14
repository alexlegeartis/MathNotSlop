import Conflicts
import Budget

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {V : Type*} [DecidableEq V]

def mass (q : ℝ) (E : Edges V) := ∑ S ∈ E, q^S.card

theorem mass_union (q : ℝ) (hq : 0≤q) (A B : Edges V) :
    mass q (A∪B) ≤ mass q A + mass q B := by
  unfold mass
  have h := Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=fun S : Finset V => q^S.card)
  have h0 : 0≤∑ S ∈ A∩B, q^S.card := Finset.sum_nonneg fun S _ => pow_nonneg hq _
  linarith

theorem mass_uniform (q : ℝ) (A : Edges V) (k : ℕ)
    (h : ∀ S ∈ A, (S : Finset V).card=k) : mass q A = (A.card : ℝ)*q^k := by
  unfold mass
  rw [Finset.sum_congr rfl (fun S hS => by rw [h S hS])]
  simp

theorem small_uniform {n d : ℕ} (p : Fin n → Point) (S : Finset (Fin n))
    (h : S∈smallEdges p d) : S.card=d := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨J,_,hj⟩ := Finset.mem_biUnion.mp hx
  rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hj).2.1,Finset.card_univ,Fintype.card_fin]

theorem combined_nonempty {n : ℕ} (p : Fin n → Point) (S : Finset (Fin n))
    (h : S∈combined p) : S.Nonempty := by
  apply Finset.card_pos.mp
  simp only [combined,pairSupports,Finset.mem_union] at h
  rcases h with (((h|h)|(((h|h)|h)|h))|h)|h
  · rw [small_uniform p S h]; decide
  · rw [small_uniform p S h]; decide
  all_goals rw [(Finset.mem_filter.mp h).2] <;> decide

theorem combined_mass {n : ℕ} (p : Fin n → Point) (q : ℝ) (hq : 0≤q) :
    mass q (combined p) ≤
      (smallEdges p 4).card*q^4+(smallEdges p 5).card*q^5+
      (intersectStock (sixEdges p) 2).card*q^10+
      (intersectStock (sixEdges p) 3).card*q^9+
      (intersectStock (sixEdges p) 4).card*q^8+
      (intersectStock (sixEdges p) 5).card*q^7+
      (triSupports (sixEdges p)).card*q^15+(quadSupports (sixEdges p)).card*q^20 := by
  have h := @mass_union (Fin n) _ q hq
  have hp : mass q (pairSupports (sixEdges p)) ≤
      mass q (intersectStock (sixEdges p) 2)+mass q (intersectStock (sixEdges p) 3)+
      mass q (intersectStock (sixEdges p) 4)+mass q (intersectStock (sixEdges p) 5) := by
    unfold pairSupports
    apply (h _ _).trans
    gcongr
    apply (h _ _).trans
    gcongr
    exact h _ _
  calc
    _ ≤ mass q (smallEdges p 4)+mass q (smallEdges p 5)+
        (mass q (intersectStock (sixEdges p) 2)+mass q (intersectStock (sixEdges p) 3)+
        mass q (intersectStock (sixEdges p) 4)+mass q (intersectStock (sixEdges p) 5))+
        mass q (triSupports (sixEdges p))+mass q (quadSupports (sixEdges p)) := by
      unfold combined
      apply (h _ _).trans
      gcongr
      apply (h _ _).trans
      gcongr
      apply (h _ _).trans
      gcongr
      exact h _ _
    _ = _ := by
      rw [mass_uniform q _ _ (small_uniform p),mass_uniform q _ _ (small_uniform p),
        mass_uniform q (intersectStock _ 2) 10 (fun _ hs => (Finset.mem_filter.mp hs).2),
        mass_uniform q (intersectStock _ 3) 9 (fun _ hs => (Finset.mem_filter.mp hs).2),
        mass_uniform q (intersectStock _ 4) 8 (fun _ hs => (Finset.mem_filter.mp hs).2),
        mass_uniform q (intersectStock _ 5) 7 (fun _ hs => (Finset.mem_filter.mp hs).2),
        mass_uniform q (triSupports _) 15 (fun _ hs => (Finset.mem_filter.mp hs).2),
        mass_uniform q (quadSupports _) 20 (fun _ hs => (Finset.mem_filter.mp hs).2)]
      ring
#print axioms combined_mass
end
end OSP.Erdos827
