import Equality
import Bound
import Sizes
open Finset
namespace Trace
variable {n d s a b : ℕ}
lemma large_gain_bound (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b))
    (hC : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V)) :
    ∑ U, gain a (B U)≤max (N n d*H s a b) (alpha n d*G s a b) := by
  have hb : 0<b := by omega
  have W := weighted_trace L hd hn hb hs B hC
  have S := sum_qz hb hs B
  exact largeBoundScalar (alpha_pos hd hn) (G_pos hab hs) S.1 W.1 S.2.1 S.2.2 W.2 (sum_gain_bound L ha hab hs B)
lemma large_size_bound (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (F : Family n d s a b) (hV : Valid F) :
    (size F:ℝ)≤max (MX n d s a b) (MY n d s a b) := by
  have hC : size F ≤ size (complete F.2 : Family n d s a b) :=
    sum_le_sum fun U _ => Nat.add_le_add_right (card_le_card (cross_bad.mp (hV.1 U))) _
  have E := size_complete (a:=a) F.2
  have R := large_gain_bound L hd hn ha hab hs F.2 hV.2
  change _ ≤ max _ _ at R
  unfold MX MY
  rw [← add_max]
  apply le_trans (show (size F:ℝ)≤(size (complete F.2 : Family n d s a b):ℝ) by exact_mod_cast hC)
  rw [E,max_comm]
  change N n d*A0 s a + (∑ U, gain a (F.2 U)) ≤ _
  linarith only [R]
lemma large_max_knot (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (F : Family n d s a b) (hm : Maximal F) :
    (∀ U, gain a (F.2 U)=H s a b+(G s a b-H s a b)*q (F.2 U)-H s a b*z (F.2 U)) ∧
    (N n d*H s a b<alpha n d*G s a b → Qsum F.2=alpha n d) ∧
    (alpha n d*G s a b<N n d*H s a b → Qsum F.2=0 ∧ Zsum F.2=0) ∧
    (N n d*H s a b=alpha n d*G s a b → Zsum F.2=(N n d/alpha n d-1)*Qsum F.2) := by
  have hb : 0<b := by omega
  have Hbound := sum_gain_bound L ha hab hs F.2
  have W := weighted_trace L hd hn hb hs F.2 hm.1.2
  have S := sum_qz hb hs F.2
  have E := size_complete (a:=a) F.2
  rw [← max_complete hm] at E
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j⟩ : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
  have HS : MX n d s a b ≤ (size F:ℝ) := by
    rw [← inStar_size hd hn (by omega) i]
    exact_mod_cast hm.2 _ (inStar_valid i)
  have HT : MY n d s a b ≤ (size F:ℝ) := by
    rw [← outStar_size ha hb hs hab j]
    exact_mod_cast hm.2 _ (outStar_valid j)
  have hM : max (N n d*H s a b) (alpha n d*G s a b) ≤ ∑ U, gain a (F.2 U) := by
    simp only [MX,MY] at HS HT
    unfold gain
    simp only [N,A0] at HS HT ⊢
    exact max_le (by linarith only [E,HT]) (by linarith only [E,HS])
  have opt := optTotals (alpha_pos hd hn) (G_pos hab hs) S.1 W.1 S.2.1 S.2.2 W.2 Hbound hM
  refine ⟨?_,opt.2⟩
  apply optPoint _ _ _ _ _ (fun U => (gain_chord L ha hab hs _).1)
  exact opt.1
theorem large_class (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (F : Family n d s a b) :
    Maximal F ↔ (MY n d s a b≤MX n d s a b ∧ ∃ i : Fin n,F=inStar i) ∨
      (MX n d s a b≤MY n d s a b ∧ ∃ i : Fin s,F=outStar i) := by
  have hb : 0<b := by omega
  constructor
  · intro hm
    have Hk := large_max_knot L hd hn ha hab hs F hm
    rcases lt_trichotomy (N n d*H s a b) (alpha n d*G s a b) with h|h|h
    · have hQ := Hk.2.1 h
      obtain ⟨i,E⟩ := interior_by_Q L hd hn ha hab hs F.2 hm.1.2 hQ
      exact Or.inl ⟨(by unfold MX MY; linarith),⟨i,(max_complete hm).trans E⟩⟩
    · have hQZ := Hk.2.2.2 h
      have hbina (U : Layer n d) : q (F.2 U)=0∨q (F.2 U)=1 := by
        rcases (gain_chord L ha hab hs _).2 (Hk.1 U) with E|E|⟨i,E⟩
        · rw [E,q_at_empty hb hs]; exact Or.inl rfl
        · rw [E,q_at_full hb hs]; exact Or.inr rfl
        · rw [E,q_at_star hb hs]; exact Or.inl rfl
      have W := weighted_trace L hd hn hb hs F.2 hm.1.2
      have hB := sum_qz hb hs F.2
      have E := tie_extreme hB.1 W.1
        (strict_binary_expansion L hd hn hb hs F.2 hm.1.2 hbina) hQZ
      rcases E with hQ|hQ
      · have hZ : Zsum F.2=0 := by rw [hQZ,hQ,mul_zero]
        obtain ⟨j,E⟩ := exterior_by_QZ L hn ha hab hs F.2 hm.1.2 hQ hZ Hk.1
        exact Or.inr ⟨(by unfold MX MY; linarith),⟨j,(max_complete hm).trans E⟩⟩
      · obtain ⟨i,E⟩ := interior_by_Q L hd hn ha hab hs F.2 hm.1.2 hQ
        exact Or.inl ⟨(by unfold MX MY; linarith),⟨i,(max_complete hm).trans E⟩⟩
    · obtain ⟨hQ,hZ⟩ := Hk.2.2.1 h
      obtain ⟨j,E⟩ := exterior_by_QZ L hn ha hab hs F.2 hm.1.2 hQ hZ Hk.1
      exact Or.inr ⟨(by unfold MX MY; linarith),⟨j,(max_complete hm).trans E⟩⟩
  · rintro (⟨h,i,rfl⟩|⟨h,j,rfl⟩)
    · refine ⟨inStar_valid i,fun T ht => ?_⟩
      have B := large_size_bound L hd hn ha hab hs T ht
      rw [max_eq_left h,← inStar_size hd hn (by omega) i] at B
      exact_mod_cast B
    · refine ⟨outStar_valid j,fun T ht => ?_⟩
      have B := large_size_bound L hd hn ha hab hs T ht
      rw [max_eq_right h,← outStar_size ha hb hs hab j] at B
      exact_mod_cast B
end Trace
