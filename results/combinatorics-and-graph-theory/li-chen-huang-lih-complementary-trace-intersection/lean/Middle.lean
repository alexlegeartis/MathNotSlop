import Expansion
open Finset
namespace Trace
variable {n d s a b : ℕ}
noncomputable def A0 (s a : ℕ) : ℝ := Fintype.card (Layer s a)
noncomputable def B0 (s b : ℕ) : ℝ := Fintype.card (Layer s b)
noncomputable def gain (a : ℕ) (B : Finset (Layer s b)) : ℝ := (B.card:ℝ)-(bad a B).card
lemma bad_strict_ratio (L : Lovasz) (ha : 0<a) (hab : a+b<s)
    (B : Finset (Layer s b)) (hn : B.Nonempty) (hf : B≠univ) :
    A0 s a * (B.card:ℝ) < B0 s b * ((bad a B).card:ℝ) := by
  have hb : b≤s := by omega
  have hcard : (B.card:ℝ) ≤ s.choose (s-b) := by
    rw [Nat.choose_symm hb,← layer_card]
    exact_mod_cast card_le_univ B
  obtain ⟨t,ht,htc⟩ := rchoose_exists (n:=s) (r:=s-b) (by omega)
    (show (1:ℝ) ≤ B.card by exact_mod_cast card_pos.mpr hn) hcard
  have htlt : t<(s:ℝ) := by
    rcases ht.2.eq_or_lt with E|E
    · exfalso; apply hf
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [E,rchoose_nat (show s-b≤s by omega),Nat.choose_symm hb,← layer_card] at htc
      have E' : Fintype.card (Layer s b)=B.card := by exact_mod_cast htc
      rw [card_univ,E']
    · exact E
  have K := (lovasz_bad L hb ha (show a≤s-b by omega) B t ht.1 htc.symm).1
  have R := ratio_strict (e:=a) (r:=s-b) (by omega) ht.1 htlt
  rw [rchoose_nat (show a≤s by omega),rchoose_nat (show s-b≤s by omega),Nat.choose_symm hb,htc] at R
  rw [A0,B0,layer_card,layer_card]
  exact R.trans_le (by
    rw [mul_comm (s.choose b:ℝ)]
    exact mul_le_mul_of_nonneg_right K (by positivity))
lemma mid_G_pos (hab : a+b<s) (hs : s<2*b) : A0 s a < B0 s b := by
  unfold A0 B0
  rw [← card_symm (show b≤s by omega)]
  exact_mod_cast layer_card_lt (show a<s-b by omega) (show 2*(s-b)≤s by omega)
lemma mid_gain (L : Lovasz) (ha : 0<a) (hab : a+b<s) (hs : s<2*b)
    (B : Finset (Layer s b)) :
    gain a B ≤ B0 s b-A0 s a ∧ (gain a B = B0 s b-A0 s a → B=univ) := by
  have hG := mid_G_pos hab hs
  have H := cast_card_pos (n:=s) (k:=b) (by omega)
  change 0<B0 s b at H
  by_cases he : B=∅
  · subst B
    simp [gain,empty_bad]; constructor
    · linarith
    · intro h; linarith
  by_cases hf : B=univ
  · subst B
    simp [gain,full_bad (by omega : a+b≤s),A0,B0]
  have R := bad_strict_ratio L ha hab B (nonempty_iff_ne_empty.mpr he) hf
  have hB : (B.card:ℝ) ≤ B0 s b := by unfold B0; exact_mod_cast card_le_univ B
  have P : gain a B < B0 s b-A0 s a := by
    apply lt_of_mul_lt_mul_left _ H.le
    unfold gain
    nlinarith only [R,mul_le_mul_of_nonneg_left hB (sub_pos.mpr hG).le]
  exact ⟨P.le,fun h => (P.ne h).elim⟩
def allLow : Family n d s a b := (fun _=>∅,fun _=>univ)
lemma allLow_valid (hs : s<2*b) : Valid (allLow : Family n d s a b) := by
  constructor
  · simp [allLow,Cross]
  · intro U V _ u _ v _ h
    have H := disjoint_card h
    rw [u.property,v.property] at H; omega
lemma allLow_complete (hab : a+b≤s) :
    (allLow : Family n d s a b) = complete (fun _=>univ) := by
  apply Prod.ext
  · funext U; simp [allLow,complete,full_bad hab]
  · rfl
lemma allLow_size : size (allLow : Family n d s a b) = Fintype.card (Layer n d)*Fintype.card (Layer s b) := by
  simp [size,allLow]
theorem middle_class (L : Lovasz) (ha : 0<a) (hab : a+b<s) (hs : s<2*b)
    (F : Family n d s a b) : Maximal F ↔ F=allLow := by
  have bound (T : Family n d s a b) :
      ∑ U, gain a (T.2 U) ≤ N n d*(B0 s b-A0 s a) := by
    calc
      _ ≤ ∑ _U : Layer n d, (B0 s b-A0 s a) := sum_le_sum fun U _ => (mid_gain L ha hab hs _).1
      _ = _ := by simp [N]; ring
  constructor
  · intro hm
    have E := max_complete hm
    have H := hm.2 allLow (allLow_valid hs)
    have S := size_complete (a:=a) F.2
    rw [← E] at S
    have hsize : (N n d)*B0 s b ≤ (size F:ℝ) := by
      simp only [N,B0]
      rw [← Nat.cast_mul,← allLow_size (a:=a)]
      exact_mod_cast H
    have E' : ∑ U, gain a (F.2 U) = ∑ _U : Layer n d, (B0 s b-A0 s a) := by
      have C := bound F
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] at C ⊢
      unfold gain at C ⊢
      simp only [N,B0,A0] at hsize C ⊢
      nlinarith only [C,hsize,S]
    have hall (U : Layer n d) : F.2 U=univ :=
      (mid_gain L ha hab hs _).2 ((sum_eq_sum_iff_of_le (fun U _ => (mid_gain L ha hab hs (F.2 U)).1)).mp E' U (mem_univ _))
    rw [E,allLow_complete hab.le]
    congr 1; funext U; exact hall U
  · rintro rfl
    refine ⟨allLow_valid hs,fun T ht => ?_⟩
    -- completing never decreases size
    have hd : size T ≤ size (complete T.2 : Family n d s a b) :=
      sum_le_sum fun U _ => Nat.add_le_add_right (card_le_card (cross_bad.mp (ht.1 U))) _
    have S := size_complete (a:=a) T.2
    have C := bound T
    unfold gain at C; unfold N A0 B0 at C
    have hh : (size (complete T.2 : Family n d s a b):ℝ) ≤
        (size (allLow : Family n d s a b):ℝ) := by
      rw [allLow_size]; push_cast
      nlinarith only [S,C]
    exact hd.trans (by exact_mod_cast hh)
end Trace
