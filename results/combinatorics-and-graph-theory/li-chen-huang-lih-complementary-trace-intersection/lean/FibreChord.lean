import Middle
import Chord
open Finset
namespace Trace
variable {s b e : ℕ}
noncomputable def D (s b : ℕ) : ℝ := ((s-1).choose (b-1):ℝ)
noncomputable def J (s e : ℕ) : ℝ := ((s-1).choose e:ℝ)
noncomputable def q (B : Finset (Layer s b)) : ℝ := max 0 (((B.card:ℝ)-D s b)/(B0 s b-D s b))
noncomputable def z (B : Finset (Layer s b)) : ℝ := max 0 ((D s b-(B.card:ℝ))/D s b)
lemma D_pos (hb : 0<b) (hs : 2*b≤s) : 0<D s b :=
  by unfold D; exact_mod_cast Nat.choose_pos (show b-1≤s-1 by omega)
lemma D_eq_rchoose (hb : 0<b) (hs : 2*b≤s) :
    rchoose ((s:ℝ)-1) (s-b) = D s b := by
  have H := Nat.choose_symm (n:=s-1) (k:=s-b) (by omega)
  rw [show s-1-(s-b)=b-1 by omega] at H
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1≤s by omega),rchoose_nat (show s-b≤s-1 by omega),← H]
  rfl
lemma J_eq_rchoose (hb : 0<b) (hs : 2*b≤s) (he : e≤s-b) :
    rchoose ((s:ℝ)-1) e = J s e := by
  rw [← Nat.cast_one,← Nat.cast_sub (show 1≤s by omega),rchoose_nat (show e≤s-1 by omega)]
  rfl
lemma B0_eq_rchoose (hs : b≤s) : rchoose s (s-b) = B0 s b := by
  rw [rchoose_nat (show s-b≤s by omega),Nat.choose_symm hs,B0,layer_card]
lemma D_lt_B0 (hb : 0<b) (hs : 2*b≤s) : D s b<B0 s b := by
  rw [← D_eq_rchoose hb hs,← B0_eq_rchoose (show b≤s by omega)]
  apply rcInc (k:=s-b) (by omega)
  · rw [← Nat.cast_one,← Nat.cast_sub (show 1≤s by omega)]; exact_mod_cast (show s-b≤s-1 by omega)
  · linarith
lemma Jb (hb : 0<b) (hs : 2*b≤s) : J s b = B0 s b - D s b := by
  have H := Nat.choose_succ_succ' (s-1) (b-1)
  rw [Nat.sub_add_cancel (show 1≤s by omega),Nat.sub_add_cancel hb] at H
  unfold J B0 D; rw [layer_card]
  have H2 : (s.choose b:ℝ)=((s-1).choose (b-1):ℝ)+(s-1).choose b := by exact_mod_cast H
  linarith
lemma qz_data (hb : 0<b) (hs : 2*b≤s) (B : Finset (Layer s b)) :
    q B ∈ Set.Icc (0:ℝ) 1 ∧ z B ∈ Set.Icc (0:ℝ) 1 ∧
    q B + z B ≤ 1 ∧
    (B.card:ℝ)=D s b+(B0 s b-D s b)*q B-D s b*z B := by
  have hD := D_pos hb hs
  have hE := sub_pos.mpr (D_lt_B0 hb hs)
  have hc : (B.card:ℝ)≤B0 s b := by unfold B0; exact_mod_cast card_le_univ B
  have hc0 : 0≤(B.card:ℝ) := by positivity
  by_cases H : (B.card:ℝ)≤D s b
  · have hq : q B=0 := by unfold q; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) hE.le)
    have hz : z B=(D s b-(B.card:ℝ))/D s b := by unfold z; exact max_eq_right (div_nonneg (sub_nonneg.mpr H) hD.le)
    rw [hq,hz]
    have h0 := div_nonneg (sub_nonneg.mpr H) hD.le
    have h1 : (D s b-(B.card:ℝ))/D s b≤1 := (div_le_one hD).mpr (by linarith)
    refine ⟨⟨le_rfl,zero_le_one⟩,⟨h0,h1⟩,by linarith,?_⟩
    field_simp; ring
  · have H' := le_of_lt (lt_of_not_ge H)
    have hz : z B=0 := by unfold z; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H') hD.le)
    have hq : q B=((B.card:ℝ)-D s b)/(B0 s b-D s b) := by unfold q; exact max_eq_right (div_nonneg (sub_nonneg.mpr H') hE.le)
    rw [hq,hz]
    have h0 := div_nonneg (sub_nonneg.mpr H') hE.le
    have h1 := (div_le_one hE).mpr (sub_le_sub_right hc _)
    refine ⟨⟨h0,h1⟩,⟨le_rfl,zero_le_one⟩,by linarith,?_⟩
    field_simp; ring
lemma qz_lo (hb : 0<b) (hs : 2*b≤s) {B : Finset (Layer s b)} (h : (B.card:ℝ)≤D s b) :
    q B=0 ∧ z B=(D s b-(B.card:ℝ))/D s b := by
  unfold q z
  exact ⟨max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr (D_lt_B0 hb hs)).le),
    max_eq_right (div_nonneg (sub_nonneg.mpr h) (D_pos hb hs).le)⟩
lemma qz_hi (hb : 0<b) (hs : 2*b≤s) {B : Finset (Layer s b)} (h : D s b≤(B.card:ℝ)) :
    z B=0 ∧ q B=((B.card:ℝ)-D s b)/(B0 s b-D s b) := by
  unfold q z
  exact ⟨max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (D_pos hb hs).le),
    max_eq_right (div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr (D_lt_B0 hb hs)).le)⟩
lemma q_positive (hb : 0<b) (hs : 2*b≤s) {B : Finset (Layer s b)} (hq : 0<q B) :
    D s b<(B.card:ℝ) := by
  by_contra! h
  rw [(qz_lo hb hs h).1] at hq; exact (lt_irrefl _ hq)
lemma shadow_chord (L : Lovasz) (hb : 0<b) (hs : 2*b≤s)
    (he : 0<e) (her : e≤s-b) (B : Finset (Layer s b)) :
    J s e + (A0 s e-J s e)*q B-J s e*z B ≤ ((bad e B).card:ℝ) ∧
    (e<s-b → ((bad e B).card:ℝ) = J s e + (A0 s e-J s e)*q B-J s e*z B →
      B=∅ ∨ B=univ ∨ ∃ i : Fin s, B=star i) := by
  have hD := D_pos hb hs
  have hE := sub_pos.mpr (D_lt_B0 hb hs)
  have hb' : b≤s := by omega
  by_cases h0 : B=∅
  · subst B
    have h := qz_lo hb hs (B:=(∅ : Finset (Layer s b))) (by simpa using hD.le)
    simp [h.1,h.2,empty_bad,hD.ne']
  by_cases h1 : B=univ
  · subst B
    have h : D s b≤((univ : Finset (Layer s b)).card:ℝ) := by simpa [B0] using (D_lt_B0 hb hs).le
    obtain ⟨hz,hq⟩ := qz_hi hb hs h
    have hq' : q (univ : Finset (Layer s b))=1 := by rw [hq,card_univ,← B0,div_self hE.ne']
    simp [hq',hz,full_bad (by omega : e+b≤s),A0]
  have hcard : (B.card:ℝ)≤s.choose (s-b) := by
    rw [Nat.choose_symm hb',← layer_card]
    exact_mod_cast card_le_univ B
  obtain ⟨t,ht,htc⟩ := rchoose_exists (n:=s) (r:=s-b) (by omega)
    (show (1:ℝ)≤B.card by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h0)) hcard
  have K := lovasz_bad L hb' he her B t ht.1 htc.symm
  have htlt : t<(s:ℝ) := by
    rcases ht.2.eq_or_lt with E|E
    · exfalso; apply h1; apply eq_of_subset_of_card_le (subset_univ _)
      rw [E,B0_eq_rchoose hb',B0] at htc; rw [card_univ]
      exact_mod_cast htc.le
    · exact E
  have hR := D_eq_rchoose hb hs
  have hJ := J_eq_rchoose hb hs her
  have hB := B0_eq_rchoose hb'
  have hA : rchoose s e=A0 s e := by rw [rchoose_nat (show e≤s by omega),A0,layer_card]
  have ht0 : ((s-b:ℕ):ℝ)≤(s:ℝ)-1 := by rw [← Nat.cast_one,← Nat.cast_sub (show 1≤s by omega)]; exact_mod_cast (show s-b≤s-1 by omega)
  rcases lt_trichotomy t ((s:ℝ)-1) with htlo|hteq|hthi
  · have htD := rcInc (k:=s-b) (by omega) ht.1 htlo
    rw [htc,hR] at htD
    obtain ⟨hq,hz⟩ := qz_lo hb hs htD.le
    rw [hq,hz]
    have eqL : J s e+(A0 s e-J s e)*0-J s e*((D s b-(B.card:ℝ))/D s b)
        = J s e*(B.card:ℝ)/D s b := by field_simp; ring
    rw [eqL]
    have RR : J s e*(B.card:ℝ)≤rchoose t e*D s b := by
      rcases her.eq_or_lt with E|E
      · subst e
        rw [← hJ, hR, htc]
        exact le_of_eq (mul_comm _ _)
      · have R := ratio_strict E ht.1 htlo
        rw [hR,hJ,htc] at R; exact R.le
    refine ⟨(div_le_iff₀ hD).mpr (RR.trans (mul_le_mul_of_nonneg_right K.1 hD.le)),?_⟩
    intro heq h
    have R := ratio_strict heq ht.1 htlo
    rw [hR,hJ,htc] at R
    have HH := (div_lt_iff₀ hD).mpr (R.trans_le (mul_le_mul_of_nonneg_right K.1 hD.le))
    linarith
  · have E : (B.card:ℝ)=D s b := by rw [← htc,hteq,hR]
    obtain ⟨hq,hz⟩ := qz_lo hb hs E.le
    rw [E,sub_self,zero_div] at hz
    rw [hq,hz]
    simp only [mul_zero,add_zero,sub_zero]
    rw [hteq,hJ] at K
    refine ⟨K.1,fun hl heq => Or.inr (Or.inr (K.2 hl heq rfl))⟩
  · have htD := rcInc (k:=s-b) (by omega) ht0 hthi
    rw [hR,htc] at htD
    obtain ⟨hz,hq⟩ := qz_hi hb hs htD.le
    rw [hq,hz,mul_zero,sub_zero]
    have eqL : J s e+(A0 s e-J s e)*(((B.card:ℝ)-D s b)/(B0 s b-D s b)) =
        (J s e*(B0 s b-D s b)+(A0 s e-J s e)*((B.card:ℝ)-D s b))/(B0 s b-D s b) := by field_simp <;> ring
    rw [eqL]
    have RR : J s e*(B0 s b-D s b)+(A0 s e-J s e)*((B.card:ℝ)-D s b)
        ≤ rchoose t e*(B0 s b-D s b) := by
      rcases her.eq_or_lt with E|E
      · subst e
        rw [← hJ,← hA,hB,hR,htc]
        ring_nf; exact le_rfl
      · have R := rcChord he E ht0 hthi htlt
        rw [hR,htc,hB,hJ,hA] at R
        linarith only [R]
    refine ⟨(div_le_iff₀ hE).mpr (RR.trans (mul_le_mul_of_nonneg_right K.1 hE.le)),?_⟩
    intro hl heq
    have R := rcChord he hl ht0 hthi htlt
    rw [hR,htc,hB,hJ,hA] at R
    have R' : J s e*(B0 s b-D s b)+(A0 s e-J s e)*((B.card:ℝ)-D s b)
        < rchoose t e*(B0 s b-D s b) := by linarith only [R]
    have HH := (div_lt_iff₀ hE).mpr (R'.trans_le (mul_le_mul_of_nonneg_right K.1 hE.le))
    linarith
end Trace
