import ShadowInput
import Ratio
import Counts
open Finset
namespace Trace
variable {n d : ℕ}
noncomputable def alpha (n d : ℕ) : ℝ := ((n-1).choose (d-1):ℝ)
noncomputable def N (n d : ℕ) : ℝ := Fintype.card (Layer n d)
lemma alpha_pos (hd : 0<d) (hn : 2*d<n) : 0 < alpha n d :=
  by unfold alpha; exact_mod_cast Nat.choose_pos (show d-1≤n-1 by omega)
lemma choose_alpha (hd : 0<d) (hn : 2*d<n) :
    rchoose (n-1:ℝ) (n-d) = alpha n d := by
  have H := Nat.choose_symm (n:=n-1) (k:=n-d) (by omega)
  rw [show n-1-(n-d)=d-1 by omega] at H
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1≤n by omega), rchoose_nat (show n-d≤n-1 by omega), ← H]
  rfl
lemma choose_res (hd : 0<d) (hn : 2*d<n) :
    rchoose (n-1:ℝ) d = N n d-alpha n d := by
  have H := Nat.choose_succ_succ' (n-1) (d-1)
  rw [Nat.sub_add_cancel (show 1≤n by omega),Nat.sub_add_cancel hd] at H
  rw [← Nat.cast_one,← Nat.cast_sub (show 1≤n by omega),rchoose_nat (show d≤n-1 by omega)]
  unfold N alpha; rw [layer_card]
  have H2 : (n.choose d:ℝ)=((n-1).choose (d-1):ℝ)+(n-1).choose d := by exact_mod_cast H
  linarith
-- use strict ratio with e=0 to obtain monotonicity on [r,∞).
lemma rchoose_strict {r : ℕ} (hr : 0<r) {x y : ℝ} (hx : (r:ℝ)≤x) (hxy : x<y) :
    rchoose x r < rchoose y r := by
  have H := ratio_strict (e:=0) hr hx hxy
  simpa [show ∀ z : ℝ, rchoose z 0 = 1 by intro z; simp [rchoose]] using H
lemma cross_disjoint_bad (T : Finset (Layer n d)) (h : Cross T T) : Disjoint T (bad d T) := by
  refine Finset.disjoint_left.mpr fun U hU hbad => ?_
  obtain ⟨V,hV,hd⟩ := mem_bad _ _ _ |>.mp hbad
  exact h U hU V hV hd
lemma expansion (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (T : Finset (Layer n d))
    (hT : Cross T T) :
    (T.card:ℝ) ≤ alpha n d ∧
    (N n d/alpha n d-1)*(T.card:ℝ) ≤ ((bad d T).card:ℝ) ∧
    (0 < T.card → (T.card:ℝ) < alpha n d →
      (N n d/alpha n d-1)*(T.card:ℝ) < ((bad d T).card:ℝ)) ∧
    ((T.card:ℝ)=alpha n d → ∃ i : Fin n,T=star i) := by
  have ha := alpha_pos hd hn
  have U : (T.card:ℝ) + ((bad d T).card:ℝ) ≤ N n d := by
    have H := card_le_univ (T ∪ bad d T)
    rw [card_union_of_disjoint (cross_disjoint_bad T hT)] at H
    unfold N; exact_mod_cast H
  by_cases h0 : T.card=0
  · have E := card_eq_zero.mp h0
    simp [h0,E,empty_bad,ha.le,ha.ne',ha.ne]
  have hb : d ≤ n := by omega
  have hcard : (T.card:ℝ) ≤ (n.choose (n-d):ℝ) := by
    rw [Nat.choose_symm hb,← layer_card]
    exact_mod_cast card_le_univ T
  obtain ⟨t,ht,htc⟩ := rchoose_exists (n:=n) (r:=n-d) (by omega)
    (show (1:ℝ)≤T.card by exact_mod_cast Nat.pos_of_ne_zero h0) hcard
  have K := lovasz_bad L hb hd (show d≤n-d by omega) T t ht.1 htc.symm
  have hN := choose_res hd hn
  have hA := choose_alpha hd hn
  have hnr : ((n-d:ℕ):ℝ) ≤ (n:ℝ)-1 := by rw [← Nat.cast_one,← Nat.cast_sub (show 1≤n by omega)]; exact_mod_cast (show n-d≤n-1 by omega)
  have htbound : t≤(n:ℝ)-1 := by
    by_contra! h
    have hx := rchoose_strict (r:=n-d) (by omega) hnr h
    have hy := rchoose_strict hd (show (d:ℝ)≤(n:ℝ)-1 by rw [← Nat.cast_one,← Nat.cast_sub (show 1≤n by omega)]; exact_mod_cast (show d≤n-1 by omega)) h
    rw [hA,htc] at hx
    rw [hN] at hy
    linarith [K.1]
  have hprod : (N n d-alpha n d)*(T.card:ℝ) ≤ alpha n d*((bad d T).card:ℝ) := by
    rcases htbound.eq_or_lt with E|E
    · rw [E,hN] at K
      rw [E,hA] at htc
      rw [← htc]
      exact mul_le_mul_of_nonneg_left K.1 ha.le |> fun H => by linarith
    · have R := ratio_strict (e:=d) (r:=n-d) (by omega) ht.1 E
      rw [hN,hA,htc] at R
      exact R.le.trans (by nlinarith only [mul_le_mul_of_nonneg_right K.1 ha.le])
  have hTc : (T.card:ℝ)≤alpha n d := by
    rcases htbound.eq_or_lt with E|E
    · rw [E,hA] at htc
      linarith
    · have H := rchoose_strict (r:=n-d) (by omega) ht.1 E
      rw [htc,hA] at H
      exact H.le
  have hscale : N n d/alpha n d-1 = (N n d-alpha n d)/alpha n d := by field_simp
  refine ⟨hTc,?_,?_,?_⟩
  · rw [hscale,div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith
  · intro hp hlt
    have htlt : t<(n:ℝ)-1 := by
      rcases htbound.eq_or_lt with E|E
      · rw [E,hA] at htc
        linarith
      · exact E
    have R := ratio_strict (e:=d) (r:=n-d) (by omega) ht.1 htlt
    rw [hN,hA,htc] at R
    rw [hscale,div_mul_eq_mul_div,div_lt_iff₀ ha]
    nlinarith only [R,mul_le_mul_of_nonneg_right K.1 ha.le]
  · intro he
    have E : t=(n:ℝ)-1 := by
      rcases htbound.eq_or_lt with E|E
      · exact E
      · have H := rchoose_strict (r:=n-d) (by omega) ht.1 E
        rw [htc,hA,he] at H; exact (lt_irrefl _ H).elim
    have hh : ((bad d T).card:ℝ)=rchoose t d := by
      rw [E,hN]
      rw [E,hN] at K
      linarith [K.1]
    exact K.2 (by omega) hh E
end Trace
