import Error
import CodeRadius
import Paley
import Scalar
import Radius
namespace TriangleArea
open Finset
noncomputable section
def liftDigit {p r : ℕ} (a : Fin r→ZMod p) (i : ℕ) : ℤ :=
  if h:i<r then (a ⟨i,h⟩).val else 0
lemma lift_bound {p r : ℕ} [NeZero p] (a : Fin r→ZMod p) (i : ℕ) (hi:i<r) :
    0≤liftDigit a i ∧ liftDigit a i≤(p:ℤ)-1 := by
  rw [liftDigit,dif_pos hi]
  have H := ZMod.val_lt (a ⟨i,hi⟩)
  omega
lemma lift_cast {p r : ℕ} [NeZero p] (a : Fin r→ZMod p) (i : Fin r) :
    (liftDigit a i.val:ZMod p)=a i := by
  rw [liftDigit,dif_pos i.isLt,Int.cast_natCast,ZMod.natCast_zmod_val]
lemma diag_cast {p r : ℕ} [NeZero p] (a b c d : Fin r→ZMod p) :
    (diagSum r (coef (liftDigit a) (liftDigit b) (liftDigit c) (liftDigit d)):ZMod p)=
      ∑ i, (a i*d i-c i*b i) := by
  unfold diagSum
  rw [←Fin.sum_univ_eq_sum_range]
  push_cast
  apply sum_congr rfl
  intro i hi
  simp [coef,lift_cast]
lemma sign_code {p : ℕ} (x : ZMod p) (l : ℤ) (h : x=(l:ZMod p) ∨ x= -(l:ZMod p)) :
    ∃ d : ℤ, (d=1∨d= -1) ∧ x=(d:ZMod p)*(l:ZMod p) := by
  rcases h with h|h
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  · exact ⟨-1,Or.inr rfl,by simpa using h⟩
lemma triple_scalar {p : ℕ} (hp:7≤p) (ho:Odd p) (S T U : ℤ)
    (hS : (S:ZMod p)=(((p-1)/2:ℕ):ZMod p) ∨ (S:ZMod p)= -(((p-1)/2:ℕ):ZMod p))
    (hT : (T:ZMod p)=(((p-1)/2:ℕ):ZMod p) ∨ (T:ZMod p)= -(((p-1)/2:ℕ):ZMod p))
    (hU : (U:ZMod p)=(((p-1)/2:ℕ):ZMod p) ∨ (U:ZMod p)= -(((p-1)/2:ℕ):ZMod p)) :
    ∀ n:ℤ, ((p:ℝ)-3)/(2*p)≤ |((S+T+U:ℤ):ℝ)/(p:ℝ)-n| := by
  let l : ℤ := ((p:ℤ)-1)/2
  have eq : (((p-1)/2:ℕ):ℤ)=l := by dsimp [l]; omega
  have E : (((p-1)/2:ℕ):ZMod p)=(l:ZMod p) := by rw [←eq,Int.cast_natCast]
  rw [E] at hS hT hU
  obtain ⟨a,ha,ea⟩ := sign_code _ l hS
  obtain ⟨b,hb,eb⟩ := sign_code _ l hT
  obtain ⟨c,hc,ec⟩ := sign_code _ l hU
  intro n
  refine AreaScale.scalar_sep hp ho (S+T+U) ?_ n
  refine ⟨a+b+c,by omega,?_⟩
  push_cast
  rw [ea,eb,ec]
  ring
lemma good_injective {n : ℕ} {e : ℝ} (he:0<e) (hn:2<n) {P : Fin n→Pt}
    (h : Good e P) : Function.Injective P := by
  intro i j eq
  by_contra hne
  obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  have Hv := h i j k hne (Ne.symm hkj) hki 0
  have E : area (P i) (P j) (P k)=0 := by
    rw [eq]
    unfold area signed det
    ring_nf <;> simp
  rw [E] at Hv
  norm_num at Hv
  linarith
theorem finite_at_radius (p m L : ℕ) [Fact p.Prime] (hp:7≤p) (hp4:p%4=3)
    (hm:Odd m) (hL:1≤L) {e : ℝ} (he:0<e)
    (ht : e<((p:ℝ)-3)/(2*p))
    (hgap : ((p:ℝ)-1)^2/((p:ℝ)*p*L)<(((p:ℝ)-3)/(2*p)-e)/3) :
    Witness e ((((p*(L*((p+1)/2)^m+1):ℕ):ℝ)^(((p+1)/2)^m))+4) (p^m) := by
  let r := ((p+1)/2)^m
  let b := L*r+1
  let B := p*b
  have hp0 : 0<p := by omega
  have hr : 1≤r := by dsimp [r]; exact one_le_pow₀ (by omega)
  have hb : 0<b := by dsimp [b]; omega
  have hB : p≤B := by dsimp [B]; exact Nat.le_mul_of_pos_right _ hb
  have hB2 : 2≤B := by omega
  have hm0 : 0<m := by obtain ⟨k,hk⟩ := hm; omega
  have hq : 2<p^m := by
    have H : p ≤ p^m := by
      cases m with
      | zero => omega
      | succ m => rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos hp0 _)
    omega
  obtain ⟨a,c,hac⟩ := AreaScale.paley_factors p m hp hp4 hm
  let A (u : Fin (p^m)) := liftDigit (a u)
  let C (u : Fin (p^m)) := liftDigit (c u)
  let P (u : Fin (p^m)) := encode p B r (A u) (C u)
  have errLt : ((p:ℝ)-1)^2*r/((p:ℝ)*((B:ℝ)-1))<(((p:ℝ)-3)/(2*p)-e)/3 := by
    apply lt_of_le_of_lt _ hgap
    have H := AreaScale.errB (p:ℝ) (L:ℝ) (r:ℝ) (by exact_mod_cast hp)
      (by exact_mod_cast hL) (by exact_mod_cast hr)
    simpa [B,b,Nat.cast_mul,Nat.cast_add] using H
  have boundA (u : Fin (p^m)) (i : ℕ) (hi:i<r) : 0≤A u i ∧ A u i≤(p:ℤ)-1 :=
    lift_bound _ _ hi
  have boundC (u : Fin (p^m)) (i : ℕ) (hi:i<r) : 0≤C u i ∧ C u i≤(p:ℤ)-1 :=
    lift_bound _ _ hi
  let D (u v : Fin (p^m)) : ℤ := diagSum r (coef (A u) (C u) (A v) (C v))
  have residues (u v : Fin (p^m)) (huv:u≠v) :
      (D u v:ZMod p)=(((p-1)/2:ℕ):ZMod p) ∨ (D u v:ZMod p)= -(((p-1)/2:ℕ):ZMod p) := by
    dsimp only [D,A,C]
    rw [diag_cast]
    exact hac u v huv
  have pair (u v : Fin (p^m)) : ∃ z:ℤ, ∃ E:ℝ, |E|<(((p:ℝ)-3)/(2*p)-e)/3 ∧
      det (P u) (P v)/2=(z:ℝ)+(D u v:ℝ)/(p:ℝ)+E := by
    obtain ⟨z,E,hE,h⟩ := encoded_pair p b r hp0 hb (by omega)
      (A u) (C u) (A v) (C v) (boundA u) (boundC u) (boundA v) (boundC v)
    exact ⟨z,E,hE.trans_lt errLt,h⟩
  have hgood : Good e P := by
    intro u v w huv hvw hwu
    obtain ⟨z1,E1,hE1,h1⟩ := pair u v
    obtain ⟨z2,E2,hE2,h2⟩ := pair v w
    obtain ⟨z3,E3,hE3,h3⟩ := pair w u
    let S := D u v + D v w + D w u
    let E := E1+E2+E3
    have hs := triple_scalar hp (AreaScale.p_odd hp4) (D u v) (D v w) (D w u)
      (residues u v huv) (residues v w hvw) (residues w u hwu)
    have hE : |E|<((p:ℝ)-3)/(2*p)-e := by
      have ha := abs_add_le E1 E2
      have hb := abs_add_le (E1+E2) E3
      unfold E
      linarith
    have H : Away e ((S:ℝ)/p+E) := away_approx (show ∀ n:ℤ, ((p:ℝ)-3)/(2*p)≤|(S:ℝ)/p-n| from hs)
      (by rw [add_sub_cancel_left]; exact hE)
    have H' := away_abs (away_shift H (z1+z2+z3))
    unfold area signed
    rw [show (det (P u) (P v)+det (P v) (P w)+det (P w) (P u))/2=
      det (P u) (P v)/2+det (P v) (P w)/2+det (P w) (P u)/2 by ring,h1,h2,h3]
    convert H' using 1
    push_cast
    dsimp [S,E]
    push_cast
    ring
  refine ⟨P,good_injective he hq hgood,?_,hgood⟩
  intro u
  exact encode_radius p B r hp0 hB2 hB (A u) (C u) (boundA u) (boundC u)
end
end TriangleArea
