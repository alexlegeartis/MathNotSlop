import PaleyRank
import RankTransfer
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
namespace AreaScale
open Matrix Finset
noncomputable section
lemma pow_mod_four {p m : ℕ} (hp:p%4=3) (hm:Odd m) : p^m%4=3 := by
  obtain ⟨k,rfl⟩ := hm
  have hp2 : p^2%4=1 := by rw [pow_two,Nat.mul_mod,hp]
  have h (k : ℕ) : (p^2)^k%4=1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih,hp2]
  rw [pow_succ,pow_mul,Nat.mul_mod,h k,hp]
lemma p_odd {p : ℕ} (hp:p%4=3) : Odd p := by
  rw [Nat.odd_iff]
  omega
lemma pow_half_odd {p m : ℕ} (hp:p%4=3) (hm:Odd m) :
    Odd ((p^m-1)/2) := by
  rw [Nat.odd_iff]
  have h := pow_mod_four hp hm
  omega
lemma zmod_two_ne {p : ℕ} [Fact p.Prime] (hp:7≤p) : (2:ZMod p)≠0 := by
  intro h
  have H := congrArg ZMod.val h
  rw [show (2:ZMod p)=(2:ℕ) by norm_num,ZMod.val_natCast_of_lt (by omega : 2<p),ZMod.val_zero] at H
  omega
def K (p m : ℕ) [Fact p.Prime] := GaloisField p m
variable (p m : ℕ) [Fact p.Prime]
abbrev GF := GaloisField p m
local instance : Fintype (GF p m) := Fintype.ofFinite _
def fieldChi (u v : GF p m) : GF p m := (u-v)^((p^m-1)/2)
def baseChi (u v : GF p m) : ZMod p := by
  classical
  exact if fieldChi p m u v=1 then 1 else if u=v then 0 else -1
lemma field_card (hm:0<m) : Fintype.card (GF p m)=p^m := by
  rw [Fintype.card_eq_nat_card,GaloisField.card p m hm.ne']
lemma chi_off (hp:7≤p) (hp4:p%4=3) (hm:Odd m) {u v : GF p m} (huv:u≠v) :
    fieldChi p m u v=1 ∨ fieldChi p m u v= -1 := by
  have hm0 : 0<m := by obtain ⟨k,hk⟩ := hm; omega
  have hq := pow_mod_four hp4 hm
  have H := FiniteField.pow_card_sub_one_eq_one (u-v) (sub_ne_zero.mpr huv)
  rw [field_card p m hm0] at H
  have H' : (fieldChi p m u v)^2=1 := by
    rw [fieldChi,←pow_mul,show (p^m-1)/2*2=p^m-1 by omega]
    exact H
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa using H')
lemma chi_diag (hp4:p%4=3) (hm:Odd m) (u : GF p m) : fieldChi p m u u=0 := by
  have hq := pow_mod_four hp4 hm
  rw [fieldChi,sub_self,zero_pow (by omega : (p^m-1)/2≠0)]
lemma chi_skew (hp4:p%4=3) (hm:Odd m) (u v : GF p m) :
    fieldChi p m u v = -fieldChi p m v u := by
  rw [fieldChi,fieldChi,show u-v= -(v-u) by ring,(pow_half_odd hp4 hm).neg_pow]
lemma chi_map (hp:7≤p) (hp4:p%4=3) (hm:Odd m) (u v : GF p m) :
    algebraMap (ZMod p) (GF p m) (baseChi p m u v)=fieldChi p m u v := by
  by_cases h : u=v
  · subst v
    rw [baseChi,chi_diag p m hp4 hm]
    simp
  · obtain h0|h0 := chi_off p m hp hp4 hm h
    · simp [baseChi,h0]
    · have hne : (-1:GF p m)≠1 := by
        intro e
        have h2 : (2:GF p m)=0 := by linear_combination -e
        have h3 : algebraMap (ZMod p) (GF p m) (2:ZMod p)=0 := by rw [map_ofNat]; exact h2
        exact zmod_two_ne hp ((algebraMap (ZMod p) (GF p m)).injective
          (h3.trans (map_zero _).symm))
      simp [baseChi,h0,h,hne]
lemma base_skew (hp:7≤p) (hp4:p%4=3) (hm:Odd m) (u v : GF p m) :
    baseChi p m u v = -baseChi p m v u := by
  apply (algebraMap (ZMod p) (GF p m)).injective
  rw [map_neg,chi_map p m hp hp4 hm,chi_map p m hp hp4 hm,chi_skew p m hp4 hm]
lemma base_off (hp:7≤p) (hp4:p%4=3) (hm:Odd m) {u v : GF p m} (huv:u≠v) :
    baseChi p m u v=1 ∨ baseChi p m u v= -1 := by
  unfold baseChi
  by_cases h : fieldChi p m u v=1
  · simp [h]
  · simp [h,huv]
/-- A rank-size factorization suffices: unlike the symplectic normal form,
    it uses r, not r/2, coordinates, with the same asymptotic exponent. -/
theorem paley_factors (hp:7≤p) (hp4:p%4=3) (hm:Odd m) :
    ∃ a b : Fin (p^m)→Fin (((p+1)/2)^m)→ZMod p,
      ∀ u v, u≠v →
        (∑ i, (a u i*b v i-a v i*b u i)) = (((p-1)/2:ℕ):ZMod p) ∨
        (∑ i, (a u i*b v i-a v i*b u i)) = -(((p-1)/2:ℕ):ZMod p) := by
  have hm0 : 0<m := by obtain ⟨k,hk⟩ := hm; omega
  let A : Matrix (GF p m) (GF p m) (ZMod p) := Matrix.of (baseChi p m)
  have he : A.map (algebraMap (ZMod p) (GF p m))=Matrix.of (fieldChi p m) := by
    ext u v
    exact chi_map p m hp hp4 hm u v
  have hp' : p=2*((p-1)/2)+1 := by omega
  have hr : (A.map (algebraMap (ZMod p) (GF p m))).rank ≤ ((p+1)/2)^m := by
    rw [he]
    change (Matrix.of fun u v : GF p m=>(u-v)^((p^m-1)/2)).rank ≤ _
    have H := paleyRank p m ((p-1)/2) hp' (id : GF p m→GF p m)
    simpa [show (p-1)/2+1=(p+1)/2 by omega] using H
  obtain ⟨a,b,h⟩ := factor (L:=GF p m) A (base_skew p m hp hp4 hm) (zmod_two_ne hp) _ hr
  let e : Fin (p^m) ≃ GF p m := (Fintype.equivFinOfCardEq (field_card p m hm0)).symm
  let lam : ZMod p := ((p-1)/2:ℕ)
  refine ⟨fun u i=>lam*a (e u) i,fun u i=>b (e u) i,?_⟩
  intro u v huv
  have he' : e u≠e v := fun eq=>huv (e.injective eq)
  have E : (∑ i,(lam*a (e u) i*b (e v) i-lam*a (e v) i*b (e u) i))=
      lam*baseChi p m (e u) (e v) := by
    rw [←show A (e u) (e v)=baseChi p m (e u) (e v) from rfl,h,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [E]
  obtain H|H := base_off p m hp hp4 hm he'
  · exact Or.inl (by simp [H,lam])
  · exact Or.inr (by simp [H,lam])
end
end AreaScale
