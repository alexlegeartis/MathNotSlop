import Blocks
import Count
open Finset
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

theorem posPart_div {t a : ℝ} (ha : 0<a) : posPart (t/a)=posPart t/a := by
  by_cases ht : 0≤t
  · simp [posPart,max_eq_left ht,max_eq_left (div_nonneg ht ha.le)]
  · simp [posPart,max_eq_right (not_le.mp ht).le,max_eq_right (div_nonpos_of_nonpos_of_nonneg (not_le.mp ht).le ha.le)]

theorem block_corr_exact {n L : ℕ} (hn : 0<n) (hML : 2^n*L≤p) :
  avg (fun x=>blockParity (p:=p) n L x*posPart (blockRaw n L x))=
      (L:ℝ)/(p:ℝ)*(parityWeighted n posPart/n) := by
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  have E : (fun x:ZMod p=>blockParity n L x*posPart (blockRaw n L x)) =
      blockFun (2^n) L (fun k=>parity n k*posPart (signSum n k/n)) := by
    ext x; unfold blockParity blockRaw blockFun
    split_ifs <;> try simp [posPart]
  rw [E,block_average hML]
  simp_rw [posPart_div hn',←mul_div_assoc]
  rw [←sum_div]
  unfold parityWeighted; ring

theorem block_mass_exact {m L : ℕ} (hm : Even m) (hML : 2^(2*m+2)*L≤p) :
  avg (subH (blockParity (p:=p) (2*m+2) L) (blockRaw (2*m+2) L))=
      (L:ℝ)/(p:ℝ)*((2:ℝ)^(2*m+2)/4) := by
  have E : subH (blockParity (p:=p) (2*m+2) L) (blockRaw (2*m+2) L)=
      blockFun (2^(2*m+2)) L (rawMask (2*m+2)) := by
    ext x
    unfold subH majorF blockParity blockRaw blockFun rawMask
    by_cases h : x.val<2^(2*m+2)*L
    · simp [h,div_pos_iff_of_pos_right (show (0:ℝ)<2*(m:ℝ)+2 by positivity)]
    · simp [h]
  rw [E,block_average hML,rawMask_mass m hm]

theorem block_corr_lower {m L : ℕ} (hm : Even m) (hML : 2^(2*m+2)*L≤p)
    (hfill : p≤2*(2^(2*m+2)*L)) :
  1/(4*((2*m+2:ℕ):ℝ)^2)≤avg (fun x=>blockParity (p:=p) (2*m+2) L x*posPart (blockRaw (2*m+2) L x)) := by
  let n:=2*m+2
  have hn : 0<(n:ℝ):=by dsimp [n]; positivity
  have hp : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have Hfill : (1:ℝ)/2≤ (L:ℝ)/p*(2:ℝ)^n := by
    have H : (p:ℝ)≤2*((2:ℝ)^n*L):=by exact_mod_cast hfill
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    linarith
  have Hcent := centralCount_lower m
  have Hcent' : (2:ℝ)^(2*m)≤((n:ℝ)-1)*(Nat.choose (2*m) m:ℝ):=by
    convert Hcent using 1
    dsimp [n]; push_cast; ring
  have Hn1 : 0<(n:ℝ)-1:=by dsimp [n]; push_cast; linarith
  have HC : (2:ℝ)^n/(2*(n:ℝ)*((n:ℝ)-1))≤(2*(Nat.choose (2*m) m:ℝ))/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    have E : (2:ℝ)^n=4*(2:ℝ)^(2*m):=by dsimp [n]; rw [pow_add]; norm_num; ring
    rw [E]
    nlinarith [mul_le_mul_of_nonneg_left Hcent' (show 0≤4*(n:ℝ) by positivity)]
  change 1/(4*(n:ℝ)^2)≤avg _
  rw [block_corr_exact (by omega) hML,parity_relu_exact m hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left HC (by positivity))
  calc
    _ ≤ (1/2:ℝ)/(2*(n:ℝ)*((n:ℝ)-1)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    _ ≤ ((L:ℝ)/p*(2:ℝ)^n)/(2*(n:ℝ)*((n:ℝ)-1)) := div_le_div_of_nonneg_right Hfill (by positivity)
    _ = _ := by ring

theorem block_mass_lower {m L : ℕ} (hm : Even m) (hML : 2^(2*m+2)*L≤p)
    (hfill : p≤2*(2^(2*m+2)*L)) :
  1/100≤avg (subH (blockParity (p:=p) (2*m+2) L) (blockRaw (2*m+2) L)) := by
  rw [block_mass_exact hm hML]
  have hp : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have H : (p:ℝ)≤2*((2:ℝ)^(2*m+2)*L):=by exact_mod_cast hfill
  apply le_trans (by norm_num : (1:ℝ)/100≤1/8)
  have E : (L:ℝ)/p*((2:ℝ)^(2*m+2)/4)=((2:ℝ)^(2*m+2)*L)/((p:ℝ)*4):=by ring
  rw [E]
  apply (le_div_iff₀ (by positivity : 0<(p:ℝ)*4)).mpr
  linarith

/-- Bit signs, read from low to high. -/
def digitSign (k i : ℕ) : ℝ := if (k/(2^i))%2=0 then 1 else -1

theorem digitSign_high {n i k : ℕ} (hi : i<n) : digitSign (2^n+k) i=digitSign k i := by
  have E : 2^n=2^(n-i)*2^i:=by rw [←pow_add, Nat.sub_add_cancel hi.le]
  have H : 0<n-i := by omega
  have HH : (2:ℕ)^(n-i)%2=0:=by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero H.ne'
    rw [hj,pow_succ,Nat.mul_mod]; simp
  unfold digitSign
  rw [E,Nat.add_comm,Nat.mul_comm (2^(n-i)) (2^i),Nat.add_mul_div_left _ _ (by positivity),Nat.add_mod,HH,add_zero,Nat.mod_mod]

theorem signSum_digits {n k : ℕ} (hk : k<2^n) : signSum n k=∑ i∈range n,digitSign k i := by
  induction n generalizing k with
  | zero=>simp [signSum,negCount]
  | succ n ih=>
    rw [sum_range_succ]
    by_cases h : k<2^n
    · have E : signSum (n+1) k=signSum n k+1:=by simp [signSum,negCount_low h,Nat.cast_add]; ring
      rw [E,ih h,digitSign,Nat.div_eq_of_lt h]
      simp
    · have H : k-2^n<2^n:=by rw [pow_succ] at hk; omega
      have E : k=2^n+(k-2^n):=by omega
      have J : signSum (n+1) k=signSum n (k-2^n)-1 := by
        unfold signSum
        rw [show negCount (n+1) k=negCount n (k-2^n)+1 by simp [negCount,h]]
        push_cast; ring
      have Hd : k/2^n=1:=by
        have h1 : 1≤k/2^n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have h2 : k/2^n<2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ] at hk; omega)
        omega
      have L : (∑ i∈range n,digitSign k i)=∑ i∈range n,digitSign (k-2^n) i:=by
        apply sum_congr rfl; intro i hi
        conv_lhs=>rw [E]
        exact digitSign_high (mem_range.mp hi)
      rw [J,ih H,L,digitSign,Hd]; norm_num <;> ring

end
end CrootLev
