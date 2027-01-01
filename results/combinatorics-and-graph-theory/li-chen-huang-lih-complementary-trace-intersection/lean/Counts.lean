import Layers
open Finset
namespace Trace
lemma cast_card_pos {n k : ℕ} (h : k≤n) : 0 < (Fintype.card (Layer n k):ℝ) := by
  rw [layer_card]; exact_mod_cast Nat.choose_pos h
lemma layer_card_lt {n a b : ℕ} (h : a<b) (hb : 2*b≤n) :
    Fintype.card (Layer n a) < Fintype.card (Layer n b) := by
  simp only [layer_card]
  induction b with
  | zero => omega
  | succ b ih =>
    have hpos : 0 < n.choose b := Nat.choose_pos (by omega)
    have hstep := Nat.choose_succ_right_eq n b
    have hlt : n.choose b < n.choose (b+1) := by
      by_contra! hh
      have hB := Nat.mul_le_mul_right (b+1) hh
      have hC := Nat.mul_lt_mul_of_pos_left (show b+1 < n-b by omega) hpos
      omega
    rcases (Nat.le_of_lt_succ h).eq_or_lt with h'|h'
    · simpa [h'] using hlt
    · exact lt_trans (ih h' (by omega)) hlt
lemma card_symm {n r : ℕ} (hr : r≤n) : Fintype.card (Layer n (n-r)) = Fintype.card (Layer n r) :=
  by simp [layer_card,Nat.choose_symm hr]
lemma star_comp_fraction (i : Fin n) (hk : 0<k) (hkn : k≤n) :
    (n:ℝ) * ((star (k:=k) i)ᶜ.card:ℝ) = (n-k:ℕ)*(Fintype.card (Layer n k):ℝ) := by
  have H := star_fraction (k:=k) i hk
  rw [Finset.card_compl,Nat.cast_sub (card_le_univ _),Nat.cast_sub hkn]
  linarith
lemma ratio_card_pred {n r : ℕ} (hr : 0<r) (hnr : r≤n) :
    (n:ℝ)*((n-1).choose r) = (n-r:ℕ)*(n.choose r:ℝ) := by
  have hn : 0<n := by omega
  have H := Nat.choose_mul_succ_eq (n-1) r
  rw [Nat.sub_add_cancel hn] at H
  exact_mod_cast (mul_comm _ _).trans (H.trans (mul_comm _ _))
lemma ratio_card_pred_star {n r : ℕ} (hr : 0<r) (hnr : r≤n) :
    (n:ℝ)*((n-1).choose (r-1)) = (r:ℝ)*(n.choose r:ℝ) := by
  have hn : 0<n := by omega
  have H := Nat.add_one_mul_choose_eq (n-1) (r-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hr] at H
  exact_mod_cast H.trans (mul_comm _ _)
end Trace
