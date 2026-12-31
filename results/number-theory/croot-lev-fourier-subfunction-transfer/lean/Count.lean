import Dyadic
import Separation
open Finset
namespace CrootLev
noncomputable section

/-- The uniform binary cube has exactly the binomial distribution of negative bits. -/
theorem count_weighted (n : ℕ) (f : ℕ→ℝ) :
  ∑ k∈range (2^n),f (negCount n k)=∑ j∈range (n+1),(n.choose j:ℝ)*f j := by
  induction n generalizing f with
  | zero=>simp [negCount]
  | succ n ih=>
    rw [pow_succ,mul_two,sum_range_add]
    have H : (∑ k∈range (2^n),f (negCount (n+1) k))=∑ k∈range (2^n),f (negCount n k):=by
      apply sum_congr rfl
      intro k hk; rw [negCount_low (mem_range.mp hk)]
    rw [H,ih]
    simp_rw [negCount_high]
    rw [ih (fun j=>f (j+1))]
    have H1 : ∑ j∈range (n+1),(n.choose j:ℝ)*f j =
        (∑ j∈range (n+1),(n.choose (j+1):ℝ)*f (j+1))+f 0 := by
      rw [sum_range_succ' (f:=fun j=>(n.choose j:ℝ)*f j),sum_range_succ (f:=fun j=>(n.choose (j+1):ℝ)*f (j+1))]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [H1,sum_range_succ' (f:=fun j=>((n+1).choose j:ℝ)*f j)]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib]
    abel

theorem centralCount_lower (m : ℕ) : (2:ℝ)^(2*m)≤((2*m:ℕ)+1:ℝ)*(Nat.choose (2*m) m:ℝ) := by
  have H := Nat.sum_range_choose (2*m)
  have H' : (∑ j∈range (2*m+1),(2*m).choose j)≤∑ _j∈range (2*m+1),(2*m).choose m:=by
    apply sum_le_sum
    intro j hj
    simpa [show 2*m/2=m by omega] using Nat.choose_le_middle j (2*m)
  rw [H] at H'
  simp at H'
  exact_mod_cast H'

def parityWeighted (n : ℕ) (f : ℝ→ℝ) : ℝ :=
  ∑ k∈range (2^n),parity n k*f (signSum n k)

theorem parityWeighted_succ (n : ℕ) (f : ℝ→ℝ) :
  parityWeighted (n+1) f=parityWeighted n (fun t=>f (t+1)-f (t-1)) := by
  unfold parityWeighted
  rw [pow_succ,mul_two,sum_range_add]
  have H : (∑ k∈range (2^n),parity (n+1) k*f (signSum (n+1) k)) =
      ∑ k∈range (2^n),parity n k*f (signSum n k+1):=by
    apply sum_congr rfl
    intro k hk
    rw [parity_low (mem_range.mp hk)]
    congr 2
    simp [signSum,negCount_low (mem_range.mp hk),Nat.cast_add]
    ring
  have J : (∑ k∈range (2^n),parity (n+1) (2^n+k)*f (signSum (n+1) (2^n+k))) =
      -∑ k∈range (2^n),parity n k*f (signSum n k-1):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [parity_high,neg_mul]
    congr 3
    simp [signSum,negCount_high,Nat.cast_add]
    ring
  rw [H,J]
  simp only [mul_sub,sum_sub_distrib]
  ring

/-- Second difference of the positive part is zero away from the central
integer lattice point, and equals two there. -/
theorem relu_second (m k : ℕ) :
  posPart (2*(m:ℝ)-2*k+2)-2*posPart (2*(m:ℝ)-2*k)+posPart (2*(m:ℝ)-2*k-2)=
  if k=m then 2 else 0 := by
  by_cases h : k=m
  · subst k; simp [posPart]
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hk|hk
    · have H : (k:ℝ)+1≤m:=by exact_mod_cast Nat.succ_le_of_lt hk
      unfold posPart
      rw [max_eq_left (by linarith : 0≤2*(m:ℝ)-2*k+2),
        max_eq_left (by linarith : 0≤2*(m:ℝ)-2*k),max_eq_left (by linarith : 0≤2*(m:ℝ)-2*k-2)]
      ring
    · have H : (m:ℝ)+1≤k:=by exact_mod_cast Nat.succ_le_of_lt hk
      unfold posPart
      rw [max_eq_right (by linarith : 2*(m:ℝ)-2*k+2≤0),
        max_eq_right (by linarith : 2*(m:ℝ)-2*k≤0),max_eq_right (by linarith : 2*(m:ℝ)-2*k-2≤0)]
      ring

/-- The exact parity-positive-part numerator, using two-bit cancellation. -/
theorem parity_relu_exact (m : ℕ) (hm : Even m) :
  parityWeighted (2*m+2) posPart=2*(Nat.choose (2*m) m:ℝ) := by
  rw [show 2*m+2=2*m+1+1 by omega,parityWeighted_succ,parityWeighted_succ]
  unfold parityWeighted
  have H : (∑ k∈range (2^(2*m)),parity (2*m) k *
      ((posPart (signSum (2*m) k+1+1)-posPart (signSum (2*m) k+1-1))-
       (posPart (signSum (2*m) k-1+1)-posPart (signSum (2*m) k-1-1)))) =
      ∑ k∈range (2^(2*m)), (if negCount (2*m) k=m then (2:ℝ) else 0) := by
    apply sum_congr rfl
    intro k hk
    have E := relu_second m (negCount (2*m) k)
    have Es : signSum (2*m) k=2*(m:ℝ)-2*(negCount (2*m) k:ℝ):=by simp [signSum,Nat.cast_mul]
    rw [Es]
    rw [show 2*(m:ℝ)-2*(negCount (2*m) k:ℝ)+1+1=2*m-2*(negCount (2*m) k:ℝ)+2 by ring,
      show 2*(m:ℝ)-2*(negCount (2*m) k:ℝ)+1-1=2*m-2*(negCount (2*m) k:ℝ) by ring,
      show 2*(m:ℝ)-2*(negCount (2*m) k:ℝ)-1+1=2*m-2*(negCount (2*m) k:ℝ) by ring,
      show 2*(m:ℝ)-2*(negCount (2*m) k:ℝ)-1-1=2*m-2*(negCount (2*m) k:ℝ)-2 by ring]
    have E' : posPart (2*(m:ℝ)-2*(negCount (2*m) k:ℝ)+2)-posPart (2*m-2*(negCount (2*m) k:ℝ))-
       (posPart (2*m-2*(negCount (2*m) k:ℝ))-posPart (2*m-2*(negCount (2*m) k:ℝ)-2)) =
      if negCount (2*m) k=m then 2 else 0 := by linarith
    rw [E']
    split_ifs with h
    · rw [parity,h,hm.neg_one_pow]; ring
    · ring
  rw [H,count_weighted (2*m) (fun j=>if j=m then (2:ℝ) else 0)]
  simp [mul_ite,show m<2*m+1 by omega]
  ring

/-- Reversal of the order of bit vectors complements every bit. -/
theorem negCount_reverse {n k : ℕ} (hk : k<2^n) :
  negCount n (2^n-1-k)+negCount n k=n := by
  induction n generalizing k with
  | zero=>simp [negCount]
  | succ n ih=>
    by_cases h : k<2^n
    · have H : 2^n-1-k<2^n:=by omega
      have E : 2^(n+1)-1-k=2^n+(2^n-1-k):=by rw [pow_succ]; omega
      rw [E,negCount_high,negCount_low h]
      linarith [ih h]
    · have H : k-2^n<2^n:=by rw [pow_succ] at hk; omega
      have E : k=2^n+(k-2^n):=by omega
      have E' : 2^(n+1)-1-k=2^n-1-(k-2^n):=by rw [pow_succ]; omega
      have he : 2^n-1-(k-2^n)<2^n:=by omega
      rw [E',negCount_low he]
      have Hk : negCount (n+1) k=negCount n (k-2^n)+1:=by simp [negCount,h]
      rw [Hk]
      linarith [ih H]

def rawMask (n k : ℕ) : ℝ := if 0<signSum n k then (1+parity n k)/2 else 0

theorem rawMask_reverse_sum (m : ℕ) (hm : Even m) {k : ℕ} (hk : k<2^(2*m+2)) :
  rawMask (2*m+2) (2^(2*m+2)-1-k)+rawMask (2*m+2) k=(1+parity (2*m+2) k)/2 := by
  have H:=negCount_reverse hk
  have Hp : parity (2*m+2) (2^(2*m+2)-1-k)=parity (2*m+2) k := by
    unfold parity
    apply neg_one_pow_congr
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨m+1-j,by omega⟩
    · rintro ⟨j,hj⟩
      exact ⟨m+1-j,by omega⟩
  have Hs : signSum (2*m+2) (2^(2*m+2)-1-k)= -signSum (2*m+2) k := by
    unfold signSum
    have E : (negCount (2*m+2) (2^(2*m+2)-1-k):ℝ)+(negCount (2*m+2) k:ℝ)=2*(m:ℝ)+2 := by exact_mod_cast H
    push_cast
    linarith
  unfold rawMask
  rw [Hp,Hs]
  by_cases hp : 0<signSum (2*m+2) k
  · simp [hp,not_lt.mpr (by linarith : -signSum (2*m+2) k≤0)]
  · by_cases hn : signSum (2*m+2) k<0
    · simp [hp,show 0< -signSum (2*m+2) k by linarith]
    · have hz : signSum (2*m+2) k=0:=by linarith
      have hc : negCount (2*m+2) k=m+1:=by
        unfold signSum at hz; push_cast at hz
        exact_mod_cast (show (negCount (2*m+2) k:ℝ)=(m:ℝ)+1 by linarith)
      have odd : Odd (m+1):=hm.add_one
      simp [hz,parity,hc,odd.neg_one_pow]

/-- Exact mass one quarter on the complete cube. -/
theorem rawMask_mass (m : ℕ) (hm : Even m) :
  ∑ k∈range (2^(2*m+2)),rawMask (2*m+2) k=(2:ℝ)^(2*m+2)/4 := by
  have H := sum_range_reflect (rawMask (2*m+2)) (2^(2*m+2))
  have J : (∑ k∈range (2^(2*m+2)),(rawMask (2*m+2) (2^(2*m+2)-1-k)+rawMask (2*m+2) k)) =
      ∑ k∈range (2^(2*m+2)),(1+parity (2*m+2) k)/2 := by
    apply sum_congr rfl
    intro k hk
    exact rawMask_reverse_sum m hm (mem_range.mp hk)
  rw [sum_add_distrib,H] at J
  have H0 : dyadicPoly (2*m+2) 1=0:=by rw [show 2*m+2=2*m+1+1 by omega,dyadicPoly_succ]; simp
  have Hz : (∑ k∈range (2^(2*m+2)),parity (2*m+2) k)=0:=by
    simp only [dyadicPoly,one_pow,mul_one,←Complex.ofReal_sum] at H0
    exact_mod_cast H0
  rw [←sum_div,sum_add_distrib,Hz] at J
  simp at J
  linarith

end
end CrootLev
