import Layers
open Finset
namespace Trace
variable {n d s a b : ℕ}
abbrev Family (n d s a b : ℕ) := (Layer n d → Finset (Layer s a)) × (Layer n d → Finset (Layer s b))
def Cross (A : Finset (Layer s a)) (B : Finset (Layer s b)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ¬ Disjoint u.val v.val
def Valid (F : Family n d s a b) : Prop :=
  (∀ U, Cross (F.1 U) (F.2 U)) ∧
  ∀ U V, Disjoint U.val V.val → Cross (F.2 U) (F.2 V)
def size (F : Family n d s a b) : ℕ := ∑ U, ((F.1 U).card + (F.2 U).card)
def Maximal (F : Family n d s a b) : Prop :=
  Valid F ∧ ∀ T : Family n d s a b, Valid T → size T ≤ size F
def bad (e : ℕ) (B : Finset (Layer s b)) : Finset (Layer s e) :=
  univ.filter (fun u => ∃ v ∈ B, Disjoint u.val v.val)
@[simp] theorem mem_bad (e : ℕ) (B : Finset (Layer s b)) (u : Layer s e) :
    u ∈ bad e B ↔ ∃ v ∈ B, Disjoint u.val v.val := by simp [bad]
def complete (B : Layer n d → Finset (Layer s b)) : Family n d s a b :=
  (fun U => (bad a (B U))ᶜ, B)
theorem cross_bad {A : Finset (Layer s a)} {B : Finset (Layer s b)} :
    Cross A B ↔ A ⊆ (bad a B)ᶜ := by
  simp [Cross,Finset.subset_iff]
theorem complete_valid {F : Family n d s a b} (h : Valid F) :
    Valid (complete F.2 : Family n d s a b) :=
  ⟨fun U => cross_bad.mpr (Subset.rfl), h.2⟩
theorem max_complete {F : Family n d s a b} (h : Maximal F) :
    F = complete F.2 := by
  apply Prod.ext
  · funext U
    have H (V : Layer n d) : F.1 V ⊆ (bad a (F.2 V))ᶜ := cross_bad.mp (h.1.1 V)
    have he := h.2 _ (complete_valid h.1)
    have hcard : ∀ V, (F.1 V).card + (F.2 V).card ≤ ((bad a (F.2 V))ᶜ).card+(F.2 V).card :=
      fun V => Nat.add_le_add_right (card_le_card (H V)) _
    have E := Finset.sum_le_sum (s:=univ) (fun V _ => hcard V)
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun V _ => hcard V)).mp
      (le_antisymm E (show _ ≤ _ from he)) U (mem_univ _)
    change F.1 U = (bad a (F.2 U))ᶜ
    exact eq_of_subset_of_card_le (H U) (by omega)
  · rfl
theorem size_complete (B : Layer n d → Finset (Layer s b)) :
    (size (complete B : Family n d s a b) : ℝ) =
    (Fintype.card (Layer n d):ℝ)*Fintype.card (Layer s a) +
    ∑ U, ((B U).card - ((bad a (B U)).card:ℝ)) := by
  classical
  unfold size complete
  push_cast
  simp only [Finset.card_compl]
  have H (u : Layer n d) : (bad a (B u)).card ≤ Fintype.card (Layer s a) := card_le_univ _
  simp_rw [Nat.cast_sub (H _)]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring
theorem empty_bad (e : ℕ) : bad (s:=s) (b:=b) e ∅ = ∅ := by ext; simp
theorem full_bad (h : a+b ≤ s) : bad a (univ : Finset (Layer s b)) = univ := by
  ext u
  simp only [mem_bad,mem_univ,true_and,iff_true]
  obtain ⟨v,hv⟩ := disjoint_exists u (l:=b) (by omega)
  exact ⟨v,hv.symm⟩
theorem bad_none (B : Finset (Layer s b)) (h : s < a+b) :
    bad a B = ∅ := by
  ext u
  simp only [mem_bad,notMem_empty,iff_false]
  rintro ⟨v,hv,hdis⟩
  have H := disjoint_card hdis
  rw [u.property,v.property] at H; omega
theorem valid_small (h : s < a+b) (hab : a<b) (F : Family n d s a b) : Valid F := by
  constructor
  · intro U; rw [cross_bad,bad_none _ h,compl_empty]; exact subset_univ _
  · intro U V _ u _ v _ hdis
    have H := disjoint_card hdis
    rw [u.property,v.property] at H; omega
theorem small_class (h : s < a+b) (hab : a<b) (F : Family n d s a b) :
    Maximal F ↔ F = (fun _ => univ, fun _ => univ) := by
  constructor
  · intro H
    have H1 := max_complete H
    have H2 : F.1 = fun _ => univ := by
      rw [H1]; funext U; simp [complete,bad_none _ h]
    let T : Family n d s a b := (fun _ => univ, fun _ => univ)
    have hT := H.2 T (valid_small h hab T)
    have le (U : Layer n d) : (F.1 U).card+(F.2 U).card ≤
        (T.1 U).card+(T.2 U).card := add_le_add (card_le_card (subset_univ _)) (card_le_card (subset_univ _))
    have E := sum_le_sum (s:=univ) (fun U _ => le U)
    apply Prod.ext H2
    funext U
    have ee := (sum_eq_sum_iff_of_le (fun U _ => le U)).mp
      (le_antisymm E (show _ ≤ _ from hT)) U (mem_univ _)
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [H2] at ee
    change (univ : Finset (Layer s a)).card + (F.2 U).card =
      (univ : Finset (Layer s a)).card + (univ : Finset (Layer s b)).card at ee
    exact (Nat.add_left_cancel ee).symm.le
  · rintro rfl
    exact ⟨valid_small h hab _, fun T _ => sum_le_sum fun U _ => add_le_add
      (card_le_card (subset_univ _)) (card_le_card (subset_univ _))⟩
end Trace
