import Dyadic
import Separation
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

theorem sum_zmod_cast {A : Type*} [AddCommMonoid A] (f : ZMod p→A) :
  ∑ x:ZMod p, f x = ∑ j∈range p,f (j:ZMod p) := by
  cases p with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ p=>
    rw [←Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv (p+1)).symm
    intro j
    change f j=f ((j.val:ℕ):ZMod (p+1))
    rw [ZMod.natCast_zmod_val]

theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (M L : ℕ) (f : ℕ→A) :
  ∑ j∈range (M*L),f j = ∑ k∈range M,∑ r∈range L,f (k*L+r) := by
  induction M with
  | zero=>simp
  | succ M ih=>rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

/-- Exact complete blocks, with zero padding on the leftover p mod 2^n values. -/
def blockFun (M L : ℕ) (f : ℕ→ℝ) (x : ZMod p) : ℝ :=
  if x.val<M*L then f (x.val/L) else 0

def blockParity (n L : ℕ) (x : ZMod p) : ℝ := blockFun (2^n) L (parity n) x

def blockRaw (n L : ℕ) (x : ZMod p) : ℝ := blockFun (2^n) L (fun k=>signSum n k/n) x

theorem blockFun_cast {M L k r : ℕ} (hML : M*L≤p) (hk : k<M) (hr : r<L) (f : ℕ→ℝ) :
  blockFun M L f ((k*L+r:ℕ):ZMod p)=f k := by
  have H : k*L+r<M*L := by
    calc k*L+r < (k+1)*L := by rw [Nat.succ_mul]; omega
         _ ≤ M*L := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr hk)
  rw [blockFun,ZMod.val_natCast_of_lt (H.trans_le hML),if_pos H]
  rw [Nat.mul_comm k L,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<L),Nat.div_eq_of_lt hr,zero_add]

theorem block_average {M L : ℕ} (hML : M*L≤p) (f : ℕ→ℝ) :
  avg (blockFun M L f : ZMod p→ℝ) = (L:ℝ)/(p:ℝ)*∑ k∈range M,f k := by
  unfold avg
  rw [sum_zmod_cast,←sum_range_add_sum_Ico _ hML]
  rw [sum_range_blocks M L]
  have H : ∑ x∈Ico (M*L) p, blockFun M L f (x:ZMod p)=0 := by
    apply sum_eq_zero
    intro x hx
    have Hx:=mem_Ico.mp hx
    rw [blockFun,ZMod.val_natCast_of_lt Hx.2,if_neg (not_lt.mpr Hx.1)]
  rw [H,add_zero]
  have H' : (∑ k∈range M,∑ r∈range L,blockFun M L f ((k*L+r:ℕ):ZMod p)) =
      ∑ k∈range M, (L:ℝ)*f k:=by
    apply sum_congr rfl
    intro k hk
    calc _ = ∑ _r∈range L,f k:=by
           apply sum_congr rfl; intro r hr
           exact blockFun_cast hML (mem_range.mp hk) (mem_range.mp hr) f
         _ = _ := by simp
  rw [H',←mul_sum]
  ring

theorem blockParity_bound (n L : ℕ) (x : ZMod p) : |blockParity n L x|≤1 := by
  unfold blockParity blockFun
  split_ifs <;> simp [parity_abs]

theorem blockParity_mean {n L : ℕ} (hn : 0<n) (hML : 2^n*L≤p) : avg (blockParity n L : ZMod p→ℝ)=0 := by
  change avg (blockFun (2^n) L (parity n) : ZMod p→ℝ)=0
  rw [block_average hML]
  have H : dyadicPoly n 1 = ((∑ k∈range (2^n),parity n k):ℝ) := by simp [dyadicPoly]
  have H0 : dyadicPoly n 1=0 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [dyadicPoly_succ]; simp
  rw [H] at H0
  have Hz : (∑ k∈range (2^n),parity n k)=0:=by exact_mod_cast H0
  simp [Hz]

theorem block_hat {n L : ℕ} (hML : 2^n*L≤p) (z : ZMod p) :
  hat (blockParity n L) z=(p:ℂ)⁻¹*dyadicPoly n ((char z)^L)*∑ r∈range L,(char z)^r := by
  unfold hat avgC
  rw [sum_zmod_cast,←sum_range_add_sum_Ico _ hML]
  rw [sum_range_blocks (2^n) L]
  have H : ∑ x∈Ico (2^n*L) p,(blockParity n L (x:ZMod p):ℂ)*char (z*(x:ZMod p))=0:=by
    apply sum_eq_zero
    intro x hx
    have Hx:=mem_Ico.mp hx
    rw [blockParity,blockFun,ZMod.val_natCast_of_lt Hx.2,if_neg (not_lt.mpr Hx.1)]
    simp
  rw [H,add_zero,mul_assoc]
  congr 1
  unfold dyadicPoly
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [blockParity,blockFun_cast hML (mem_range.mp hk) (mem_range.mp hr)]
  have Hchar (j : ℕ) : char (z*(j:ZMod p))=(char z)^j := by
    rw [←ZMod.natCast_zmod_val z,←Nat.cast_mul,char_natCast,char_natCast,pow_mul]
  rw [Hchar,pow_add,mul_comm k L,pow_mul]
  ring

theorem block_hat_bound {m L : ℕ} (hML : 2^(2*m)*L≤p) (z : ZMod p) :
  ‖hat (blockParity (2*m) L) z‖≤(4/5:ℝ)^m := by
  rw [block_hat hML z,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  have H : ‖∑ r∈range L,(char z)^r‖≤L:=by
    apply (norm_sum_le _ _).trans
    simp [norm_pow,char_norm]
  have HH:=dyadicPoly_even_bound m ((char z)^L) (by simp [norm_pow,char_norm])
  have H' := mul_le_mul HH H (norm_nonneg _) (by positivity : 0≤(16/5:ℝ)^m)
  have hp0 : 0<(p:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have H'' : (2:ℝ)^(2*m)*(L:ℝ)≤p:=by exact_mod_cast hML
  calc
    _ = (p:ℝ)⁻¹*(‖dyadicPoly (2*m) (char z^L)‖*‖∑ r∈range L,(char z)^r‖):=by ring
    _ ≤ (p:ℝ)⁻¹*((16/5:ℝ)^m*L) := mul_le_mul_of_nonneg_left H' (inv_nonneg.mpr hp0.le)
    _ = ((4/5:ℝ)^m)*((p:ℝ)⁻¹*(2:ℝ)^(2*m)*L) := by
      rw [pow_mul,show (16/5:ℝ)=4/5*2^2 by norm_num,mul_pow]; ring
    _ ≤ (4/5:ℝ)^m:=by
      have H''' : (p:ℝ)⁻¹*(2:ℝ)^(2*m)*L≤1 := by
        rw [mul_assoc,inv_mul_le_iff₀ hp0, mul_one]; exact H''
      simpa using mul_le_mul_of_nonneg_left H''' (by positivity : 0≤(4/5:ℝ)^m)

end
end CrootLev
