import Fibres
import RChoose
open Finset
namespace Trace
variable {n r e : ℕ}
def shadow (F : Finset (Layer n r)) : Finset (Layer n e) :=
  univ.filter (fun u => ∃ v ∈ F, u.val ⊆ v.val)
@[simp] theorem mem_shadow (F : Finset (Layer n r)) (u : Layer n e) :
    u ∈ shadow F ↔ ∃ v ∈ F, u.val ⊆ v.val := by simp [shadow]
def completeLayer (D : Finset (Fin n)) : Finset (Layer n r) :=
  univ.filter (fun u => u.val ⊆ D)
@[simp] theorem mem_completeLayer (D : Finset (Fin n)) (u : Layer n r) :
    u ∈ completeLayer D ↔ u.val ⊆ D := by simp [completeLayer]
-- Lovász's theorem, iterated to any lower positive rank; equality via strict monotonicity at each iteration.
def Lovasz : Prop :=
  ∀ (n r e : ℕ) (F : Finset (Layer n r)) (t : ℝ),
    0 < e → e ≤ r → (r:ℝ) ≤ t → (F.card:ℝ) = rchoose t r →
    rchoose t e ≤ ((shadow (e:=e) F).card:ℝ) ∧
    (e < r → ((shadow (e:=e) F).card:ℝ) = rchoose t e →
      ∃ D : Finset (Fin n), (D.card:ℝ) = t ∧ F = completeLayer D)
theorem bad_shadow {b : ℕ} (hb : b ≤ n) (B : Finset (Layer n b)) :
    bad e B = shadow (e:=e) (B.map (compl_layer hb).toEmbedding) := by
  ext u
  simp only [mem_bad, mem_shadow,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v,hv,hd⟩
    exact ⟨compl_layer hb v,⟨v,hv,rfl⟩,disjoint_iff_compl.mp hd⟩
  · rintro ⟨v,⟨w,hw,rfl⟩,h⟩
    exact ⟨w,hw,disjoint_iff_compl.mpr h⟩
theorem compl_complete_star {b : ℕ} (hb : b ≤ n) (B : Finset (Layer n b))
    (D : Finset (Fin n)) (hc : D.card = n-1) (hn : 0<n)
    (h : B.map (compl_layer hb).toEmbedding = completeLayer D) :
    ∃ i : Fin n, B = star i := by
  have H : Dᶜ.card = 1 := by rw [Finset.card_compl,Fintype.card_fin,hc]; omega
  obtain ⟨i,hi⟩ := card_eq_one.mp H
  refine ⟨i,?_⟩
  ext u
  have m : u ∈ B ↔ compl_layer hb u ∈ B.map (compl_layer hb).toEmbedding := by simp
  rw [m,h,mem_completeLayer,mem_star]
  change u.valᶜ ⊆ D ↔ i ∈ u.val
  rw [← compl_subset_compl,hi]
  simp
theorem lovasz_bad (L : Lovasz) {b : ℕ} (hb : b ≤ n) (he : 0<e) (her : e≤n-b)
    (B : Finset (Layer n b)) (t : ℝ) (ht : (n-b:ℕ) ≤ t)
    (hc : (B.card:ℝ) = rchoose t (n-b)) :
    rchoose t e ≤ ((bad e B).card:ℝ) ∧
    (e<n-b → ((bad e B).card:ℝ) = rchoose t e → t=(n:ℝ)-1 → ∃ i : Fin n, B=star i) := by
  have P := L n (n-b) e (B.map (compl_layer hb).toEmbedding) t he her ht (by simpa)
  rw [bad_shadow hb B]
  refine ⟨P.1,fun hh heq ht' => ?_⟩
  obtain ⟨D,hD,hf⟩ := P.2 hh heq
  have hn : 0<n := by omega
  have hD' : D.card=n-1 := by
    rw [ht',← Nat.cast_one,← Nat.cast_sub hn] at hD
    exact_mod_cast hD
  exact compl_complete_star hb B D hD' hn hf
end Trace
