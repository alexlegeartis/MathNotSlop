import Regular
namespace StringIP
open Matrix Finset
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
local instance (U : Subgroup G) : Fintype U := Fintype.ofFinite U
def Fixed (U:Subgroup G) (v:G→ℝ) : Prop := ∀ g∈U, ∀ i, v (g*i)=v i
lemma P_mulVec (U:Subgroup G) (v:G→ℝ) (i:G) :
    (P U).mulVec v i=(Nat.card U:ℝ)⁻¹ * ∑ h:U,v ((h:G)⁻¹*i) := by
  rw [P,Matrix.smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul]
  simp only [Finset.sum_apply,L_mulVec]
lemma P_fixed (U:Subgroup G) (v:G→ℝ) : Fixed U ((P U).mulVec v) := by
  intro g hg i
  rw [P_mulVec,P_mulVec]
  congr 1
  let e : U≃U := Equiv.mulLeft (⟨g,hg⟩:U)
  calc (∑ h:U,v ((h:G)⁻¹*(g*i))) =
      ∑ h:U,v (((e h:G)⁻¹)*(g*i)) := (Equiv.sum_comp e (fun h:U=>v ((h:G)⁻¹*(g*i)))).symm
    _ = ∑ h:U,v ((h:G)⁻¹*i) := by
      apply Finset.sum_congr rfl
      intro h hh
      change v ((g*(h:G))⁻¹*(g*i))=v ((h:G)⁻¹*i)
      simp [mul_assoc]
lemma P_id_of_fixed (U:Subgroup G) (v:G→ℝ) (hv:Fixed U v) : (P U).mulVec v=v := by
  funext i
  rw [P_mulVec]
  have E : (∑ h:U,v ((h:G)⁻¹*i))=Nat.card U*v i := by
    calc (∑ h:U,v ((h:G)⁻¹*i)) = ∑ h:U,v i := Finset.sum_congr rfl fun h _=>hv _ (U.inv_mem h.2) i
      _ = _ := by simp [Nat.card_eq_fintype_card,nsmul_eq_mul]
  rw [E,←mul_assoc,inv_mul_cancel₀ (card_posR U).ne',one_mul]
lemma P_idempotent (U:Subgroup G) : P U * P U=P U := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←Matrix.mulVec_mulVec]
  exact P_id_of_fixed U _ (P_fixed U v)
lemma fixed_iff_P (U:Subgroup G) (v:G→ℝ) :
    Fixed U v ↔ (P U).mulVec v=v := by
  exact ⟨P_id_of_fixed U v,fun h=>h ▸ P_fixed U v⟩
variable {n:ℕ}
lemma fixed_gen_iff (r:Fin n→G) (I:Finset (Fin n)) (v:G→ℝ) :
    Fixed (gen r I) v ↔ ∀ j∈I, ∀ x, v (r j*x)=v x := by
  constructor
  · intro H j hj; exact H _ (gen_mem hj)
  · intro H g hg
    unfold gen at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨j,hj,rfl⟩ := hg
      exact H j hj
    | one => simp
    | mul f g hf hg ihf ihg =>
      intro x; rw [mul_assoc,ihf,ihg]
    | inv f hf ih =>
      intro x
      have h := ih (f⁻¹*x)
      simpa [mul_assoc] using h.symm
end
end StringIP
