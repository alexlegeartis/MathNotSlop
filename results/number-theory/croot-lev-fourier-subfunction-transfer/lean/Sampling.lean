import Grid
import Spectrum
open Finset
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p] [Fact p.Prime]

def idealBase (p : ℕ) (x : ZMod p) : ℝ := baseSign p (x-1)

def powerScale (n i : ℕ) : ZMod p := 2^(n-(i+1))

theorem two_ne_zero_zmod (hp : 3≤p) : (2:ZMod p)≠0 := by
  intro h
  have H := congrArg ZMod.val h
  rw [←Nat.cast_two,ZMod.val_natCast_of_lt (by omega : 2<p),ZMod.val_zero] at H
  omega

theorem powerScale_ne (hp : 3≤p) (n i : ℕ) : powerScale (p:=p) n i≠0 :=
  pow_ne_zero _ (two_ne_zero_zmod hp)

theorem idealBase_formula (hp : 3≤p) {x : ZMod p} (hx : x≠0) :
  idealBase p x=if 2*x.val<p then 1 else -1 := by
  have hpOdd : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have Hv : (1:ZMod p).val=1:=by rw [←Nat.cast_one,ZMod.val_natCast_of_lt (by omega : 1<p)]
  have Hx : 0<x.val := ZMod.val_pos.mpr hx
  have hxlt:=x.val_lt
  unfold idealBase
  rw [baseSign_formula (by omega),ZMod.val_sub (by rw [Hv]; omega),Hv]
  have H1 : x.val-1<p/2↔2*x.val<p:=by omega
  have H2 : x.val-1<2*(p/2):=by omega
  simp [H1,H2]

theorem quotient_parity (a : ℕ) : (2*a/p)%2=(2*(a%p))/p := by
  have H : 2*(a%p)/p<2 := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (by
    have H:=Nat.mod_lt a (NeZero.pos p)
    omega)
  have E : 2*a=2*(a%p)+(2*(a/p))*p := by
    have Ha:=Nat.div_add_mod a p
    nlinarith
  rw [E,Nat.mul_comm (2*(a/p)) p,Nat.add_mul_div_left _ _ (NeZero.pos p),Nat.add_mod]
  have Hz : (2*(a/p))%2=0:=by simp [Nat.mul_mod]
  rw [Hz,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt H]

theorem scale_bit {n i : ℕ} (hi : i<n) (hp : 3≤p) {x : ZMod p} (hx : x≠0)
    {k : ℕ} (hk : (2^n*x.val)/p=k) :
  idealBase p (powerScale n i*x)=digitSign k i := by
  let j:=n-(i+1)
  have hsc : powerScale (p:=p) n i*x≠0:=mul_ne_zero (powerScale_ne hp n i) hx
  have Hpow : ((2:ℕ)^j:ZMod p)=powerScale n i := by simp [powerScale,j]
  have Hval : (powerScale n i*x).val=((2^j*x.val)%p):=by
    have E : powerScale n i*x=((2^j*x.val:ℕ):ZMod p):=by
      push_cast
      rw [ZMod.natCast_zmod_val]
      rfl
    rw [E,ZMod.val_natCast]
  have Hscale : 2^n=(2*(2^j))*2^i:=by
    dsimp [j]
    rw [←pow_succ',←pow_add]
    congr 1; omega
  have Hdiv : k/2^i=(2*(2^j*x.val))/p:=by
    rw [←hk,Hscale]
    rw [show (2*2^j*2^i)*x.val=(2*(2^j*x.val))*2^i by ring,
      Nat.div_div_eq_div_mul,mul_comm p,←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by positivity : 0<2^i)]
  rw [idealBase_formula hp hsc,Hval,digitSign,Hdiv,quotient_parity]
  have E : 2*(2^j*x.val%p)<p↔2*(2^j*x.val%p)/p=0:=by
    rw [Nat.div_eq_zero_iff]; simp [NeZero.ne p]
  by_cases H : 2*(2^j*x.val%p)<p
  · rw [if_pos H,if_pos (E.mp H)]
  · rw [if_neg H,if_neg (fun h=>H (E.mpr h))]

/-- The good part of a complete tile lies in the same ideal dyadic cell. -/
theorem good_cell {M L r x : ℕ} (hM : 0<M) (hL : 0<L) (hpEq : p=M*L+r)
    (hx : x<M*L) (hrem : r≤x%L) : (M*x)/p=x/L := by
  let k:=x/L
  let s:=x%L
  have hxEq : x=k*L+s:=by dsimp [k,s]; rw [Nat.mul_comm,Nat.div_add_mod]
  have hk : k<M:=(Nat.div_lt_iff_lt_mul hL).mpr hx
  have hs : s<L:=Nat.mod_lt _ hL
  have Hk : k*r≤M*s:= (Nat.mul_le_mul_right r hk.le).trans (Nat.mul_le_mul_left M hrem)
  have hlow : k*p≤M*x:=by rw [hpEq,hxEq]; nlinarith
  have hxu : x<(k+1)*L:=by rw [hxEq,Nat.succ_mul]; omega
  have hhigh : M*x<(k+1)*p:=by
    calc M*x < M*((k+1)*L) := Nat.mul_lt_mul_of_pos_left hxu hM
         _ = (k+1)*(M*L) := by ring
         _ ≤ (k+1)*p := Nat.mul_le_mul_left _ (by omega)
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr hhigh))
    ((Nat.le_div_iff_mul_le (NeZero.pos p)).mpr (by simpa [mul_comm] using hlow))

def rawTest (p n : ℕ) [NeZero p] [Fact p.Prime] (x : ZMod p) : ℝ := (n:ℝ)⁻¹*∑ i∈range n,idealBase p (powerScale n i*x)

def smoothedTest (p n Q : ℕ) [NeZero p] [Fact p.Prime] (x : ZMod p) : ℝ := (n:ℝ)⁻¹*∑ i∈range n,smooth p Q (powerScale n i*x-1)

theorem rawTest_bound {n : ℕ} (hn : 0<n) (x : ZMod p) : |rawTest p n x|≤1 := by
  unfold rawTest
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have H : |∑ i∈range n,idealBase p (powerScale n i*x)|≤n:=by
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _i∈range n,(1:ℝ):=sum_le_sum (fun i hi=>baseSign_bound _)
         _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne')]

theorem blockRaw_bound {n : ℕ} (hn : 0<n) (L : ℕ) (x : ZMod p) : |blockRaw n L x|≤1 := by
  unfold blockRaw blockFun
  split_ifs with h
  · rw [abs_div,abs_of_pos (by exact_mod_cast hn : 0<(n:ℝ))]
    exact (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr (signSum_bound n _)
  · simp

theorem good_raw_eq {n L r : ℕ} (hn : 0<n) (hL : 0<L) (hp : 3≤p) (hpEq : p=2^n*L+r)
    (x : ZMod p) (hblock : x.val<2^n*L) (hrem : r<x.val%L) : rawTest p n x=blockRaw n L x := by
  have hx : x≠0 := by intro hx; simp [hx] at hrem
  have hcell:=good_cell (by positivity : 0<2^n) hL hpEq hblock hrem.le
  have hk : x.val/L<2^n := (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [mul_comm] using hblock)
  unfold rawTest blockRaw blockFun
  rw [if_pos hblock]
  change (n:ℝ)⁻¹*(∑ i∈range n,idealBase p (powerScale n i*x))=signSum n (x.val/L)/(n:ℝ)
  rw [signSum_digits hk,div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact scale_bit (mem_range.mp hi) hp hx hcell

theorem grid_error {n L r : ℕ} (hn : 0<n) (hL : 0<L) (hp : 3≤p) (hpEq : p=2^n*L+r)
    (hr : r<2^n) (hrL : r<L) :
  avg (fun x=>|rawTest p n x-blockRaw n L x|)≤4*(2:ℝ)^(2*n)/p := by
  unfold avg
  rw [sum_zmod_cast]
  have hML : 2^n*L≤p:=by omega
  have Hbound (j : ℕ) : |rawTest p n (j:ZMod p)-blockRaw n L (j:ZMod p)|≤2 :=
    (abs_sub _ _).trans (by linarith [rawTest_bound hn (j:ZMod p),blockRaw_bound hn L (j:ZMod p)])
  rw [←sum_range_add_sum_Ico _ hML,sum_range_blocks (2^n) L]
  have H₁ : ∑ k∈range (2^n),∑ s∈range L,|rawTest p n ((k*L+s:ℕ):ZMod p)-blockRaw n L ((k*L+s:ℕ):ZMod p)|≤
      (2:ℝ)^n*(2*((r:ℝ)+1)) := by
    have H (k : ℕ) (hk : k<2^n) : ∑ s∈range L,|rawTest p n ((k*L+s:ℕ):ZMod p)-blockRaw n L ((k*L+s:ℕ):ZMod p)|≤2*((r:ℝ)+1):=by
      rw [←sum_range_add_sum_Ico _ (by omega : r+1≤L)]
      have Htail : ∑ s∈Ico (r+1) L,|rawTest p n ((k*L+s:ℕ):ZMod p)-blockRaw n L ((k*L+s:ℕ):ZMod p)|=0:=by
        apply sum_eq_zero
        intro s hs
        have hs':=mem_Ico.mp hs
        have Hcell : k*L+s<2^n*L := by
          calc k*L+s < (k+1)*L := by rw [Nat.succ_mul]; omega
               _ ≤ _ := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr hk)
        have Hval : (((k*L+s:ℕ):ZMod p)).val=k*L+s:=ZMod.val_natCast_of_lt (Hcell.trans_le hML)
        have Hmod : r<(((k*L+s:ℕ):ZMod p)).val%L:=by
          rw [Hval,Nat.mul_comm k L,Nat.mul_add_mod,Nat.mod_eq_of_lt hs'.2]; omega
        rw [good_raw_eq hn hL hp hpEq _ (by rwa [Hval]) Hmod,sub_self,abs_zero]
      rw [Htail,add_zero]
      calc _ ≤ ∑ _s∈range (r+1),(2:ℝ):=sum_le_sum (fun s hs=>Hbound _)
           _ = _ := by simp; ring
    calc _ ≤ ∑ _k∈range (2^n),2*((r:ℝ)+1) := sum_le_sum (fun k hk=>H k (mem_range.mp hk))
         _ = _ := by simp
  have H₂ : ∑ j∈Ico (2^n*L) p,|rawTest p n (j:ZMod p)-blockRaw n L (j:ZMod p)|≤2*(r:ℝ):=by
    calc _ ≤ ∑ _j∈Ico (2^n*L) p,(2:ℝ):=sum_le_sum (fun j hj=>Hbound _)
         _ = _ := by simp [Nat.card_Ico,show p-2^n*L=r by omega]; ring
  have Hsum := add_le_add H₁ H₂
  have Hsum' : (2:ℝ)^n*(2*((r:ℝ)+1))+2*(r:ℝ)≤4*(2:ℝ)^(2*n) := by
    have Hrm : (r:ℝ)+1≤(2:ℝ)^n:=by exact_mod_cast Nat.succ_le_of_lt hr
    have Hm : 1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
    rw [mul_comm 2 n,pow_mul]
    nlinarith [mul_le_mul_of_nonneg_left Hrm (show 0≤2*(2:ℝ)^n by positivity),mul_nonneg (sub_nonneg.mpr Hm) (show 0≤(2:ℝ)^n by positivity)]
  rw [div_eq_mul_inv,mul_comm (4*(2:ℝ)^(2*n))]
  exact mul_le_mul_of_nonneg_left (Hsum.trans Hsum') (inv_nonneg.mpr (Nat.cast_nonneg p))

end
end CrootLev
