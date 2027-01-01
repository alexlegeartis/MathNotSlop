import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic
noncomputable section
namespace T13
open Subgroup
-- Perfect = equality with commutator subgroup; complete = centerless + all automorphisms inner.
def Perfect (H : Type*) [Group H] : Prop := commutator H = ⊤
def Complete (H : Type*) [Group H] : Prop :=
  center H = ⊥ ∧ Function.Surjective (MulAut.conj : H → MulAut H)

variable {C H : Type*} [CommGroup C] [Group H]

lemma center_pair (hc : center H = ⊥) (F : MulAut (C × H)) (c : C) :
    (F (c,1)).2 = 1 := by
  have hc0 : (c, (1 : H)) ∈ center (C × H) := by
    rw [Subgroup.mem_center_iff]
    intro x
    ext <;> simp [mul_comm]
  have hc1 : F (c,1) ∈ center (C × H) :=
    (characteristic_iff_le_comap.mp (inferInstance : (center (C × H)).Characteristic) F) hc0
  have hc2 : (F (c,1)).2 ∈ center H := by
    rw [Subgroup.mem_center_iff] at hc1 ⊢
    intro x
    exact congrArg Prod.snd (hc1 (1,x))
  rwa [hc, Subgroup.mem_bot] at hc2

lemma commutator_pair (hp : Perfect H) (F : MulAut (C × H)) (h : H) :
    (F (1,h)).1 = 1 := by
  have e : commutator (C × H) = (⊥ : Subgroup C).prod (⊤ : Subgroup H) := by
    rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
      ← commutator_def, ← commutator_def, commutator_eq_bot C, hp]
  have h0 : ((1 : C),h) ∈ commutator (C × H) := by
    rw [e, Subgroup.mem_prod]
    exact ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top h⟩
  have h1 : F (1,h) ∈ commutator (C × H) :=
    (characteristic_iff_le_comap.mp (inferInstance : (commutator (C × H)).Characteristic) F) h0
  rw [e, Subgroup.mem_prod, Subgroup.mem_bot] at h1
  exact h1.1

def restrictLeft (hc : center H = ⊥) (F : MulAut (C × H)) : MulAut C where
  toFun c := (F (c,1)).1
  invFun c := (F.symm (c,1)).1
  left_inv c := by
    have e : ((F (c,1)).1, (1 : H)) = F (c,1) := by
      ext <;> simp [center_pair hc F]
    change (F.symm ((F (c,1)).1,1)).1 = c
    rw [e, F.symm_apply_apply]
  right_inv c := by
    have e : ((F.symm (c,1)).1, (1 : H)) = F.symm (c,1) := by
      ext <;> simp [center_pair hc F.symm]
    change (F ((F.symm (c,1)).1,1)).1 = c
    rw [e, F.apply_symm_apply]
  map_mul' c d := by
    change (F (c*d,1)).1 = (F (c,1)).1 * (F (d,1)).1
    rw [show (c*d, (1 : H)) = (c,1)*(d,1) by simp, map_mul]
    rfl

def restrictRight (hp : Perfect H) (F : MulAut (C × H)) : MulAut H where
  toFun h := (F (1,h)).2
  invFun h := (F.symm (1,h)).2
  left_inv h := by
    have e : ((1 : C),(F (1,h)).2) = F (1,h) := by
      ext <;> simp [commutator_pair hp F]
    change (F.symm (1,(F (1,h)).2)).2 = h
    rw [e, F.symm_apply_apply]
  right_inv h := by
    have e : ((1 : C),(F.symm (1,h)).2) = F.symm (1,h) := by
      ext <;> simp [commutator_pair hp F.symm]
    change (F (1,(F.symm (1,h)).2)).2 = h
    rw [e, F.apply_symm_apply]
  map_mul' h i := by
    change (F (1,h*i)).2 = (F (1,h)).2 * (F (1,i)).2
    rw [show ((1 : C),h*i) = (1,h)*(1,i) by simp, map_mul]
    rfl

def splitAut (hp : Perfect H) (hc : center H = ⊥) :
    (MulAut C × MulAut H) ≃ MulAut (C × H) where
  toFun a := a.1.prodCongr a.2
  invFun F := (restrictLeft hc F, restrictRight hp F)
  left_inv a := by
    apply Prod.ext
    · ext c
      rfl
    · ext h
      rfl
  right_inv F := by
    apply MulEquiv.ext
    intro x
    change ((F (x.1,1)).1, (F (1,x.2)).2) = F x
    have e : (x.1, (1 : H))*((1 : C),x.2) = x := by ext <;> simp
    calc
      _ = F (x.1,1) * F (1,x.2) := by
        ext <;> simp [center_pair hc F, commutator_pair hp F]
      _ = F x := by rw [← map_mul,e]

lemma conj_inj_of_center (hc : center H = ⊥) :
    Function.Injective (MulAut.conj : H → MulAut H) := by
  intro a b hab
  have h : MulAut.conj (b⁻¹*a) = 1 := by rw [map_mul, map_inv, hab]; simp
  have hem : b⁻¹*a ∈ center H := by
    rw [Subgroup.mem_center_iff]
    intro x
    have he := congrArg (fun F : MulAut H => F x) h
    change (b⁻¹*a)*x*(b⁻¹*a)⁻¹ = x at he
    rw [mul_inv_eq_iff_eq_mul] at he
    exact he.symm
  rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at hem
  exact hem.symm

theorem card_aut_complete (hc : Complete H) : Nat.card (MulAut H) = Nat.card H := by
  exact Nat.card_congr (Equiv.ofBijective _ ⟨conj_inj_of_center hc.1, hc.2⟩).symm

theorem card_aut_prod [Finite C] [IsCyclic C] (hp : Perfect H) (hc : Complete H) :
    Nat.card (MulAut (C × H)) = (Nat.card C).totient * Nat.card H := by
  rw [← Nat.card_congr (splitAut (C:=C) hp hc.1), Nat.card_prod,
    IsCyclic.card_mulAut, card_aut_complete hc]
end T13
