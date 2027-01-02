import Infinite
namespace TriangleArea
open Finset
noncomputable section
def xcode (B d : ℕ) (a : ℕ→ℤ) : ℝ := ∑ i∈range d, (a i:ℝ)*(B:ℝ)^i
def ycode (p B d : ℕ) (b : ℕ→ℤ) : ℝ := (2/(p:ℝ))*∑ j∈range d,(b j:ℝ)*(1/(B:ℝ))^j
def encode (p B d : ℕ) (a b : ℕ→ℤ) : Pt := (xcode B d a,ycode p B d b)
def coef (a b c d : ℕ→ℤ) (i j : ℕ) : ℤ := a i*d j-c i*b j
def wgt (p B i j : ℕ) : ℝ := ((B:ℝ)^i*(1/(B:ℝ))^j)/(p:ℝ)
lemma half_det_sum (p B n : ℕ) (a b c d : ℕ→ℤ) :
    det (encode p B n a b) (encode p B n c d)/2 =
      ∑ i∈range n,∑ j∈range n,(coef a b c d i j:ℝ)*wgt p B i j := by
  unfold det encode xcode ycode
  dsimp only
  simp only [coef,Int.cast_sub,Int.cast_mul,wgt]
  -- distribute products of the coordinate sums before recombining
  have E1 :
      (∑ i∈range n,(a i:ℝ)*(B:ℝ)^i)* (2/(p:ℝ)*(∑ j∈range n,(d j:ℝ)*(1/(B:ℝ))^j)) / 2 =
        ∑ i∈range n,∑ j∈range n, (a i:ℝ)*(d j:ℝ)*((B:ℝ)^i*(1/(B:ℝ))^j/(p:ℝ)) := by
    rw [Finset.sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    rw [←mul_assoc,Finset.mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    ring
  have E2 :
      ((∑ j∈range n,(b j:ℝ)*(1/(B:ℝ))^j)* (2/(p:ℝ)))* (∑ i∈range n,(c i:ℝ)*(B:ℝ)^i) / 2 =
        ∑ i∈range n,∑ j∈range n, (c i:ℝ)*(b j:ℝ)*((B:ℝ)^i*(1/(B:ℝ))^j/(p:ℝ)) := by
    rw [Finset.mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc,Finset.sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    ring
  rw [sub_div,E1]
  rw [show (2/(p:ℝ)*(∑ j∈range n,(b j:ℝ)*(1/(B:ℝ))^j))*(∑ i∈range n,(c i:ℝ)*(B:ℝ)^i) =
      ((∑ j∈range n,(b j:ℝ)*(1/(B:ℝ))^j)*(2/(p:ℝ)))*(∑ i∈range n,(c i:ℝ)*(B:ℝ)^i) by ring,E2]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  ring
lemma wgt_eq (p B i : ℕ) (hB:0<B) : wgt p B i i=1/(p:ℝ) := by
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  unfold wgt
  rw [one_div_pow,mul_one_div_cancel (pow_ne_zero _ hB'.ne')]
lemma wgt_high (p B i h : ℕ) (hB:0<B) :
    wgt p B i (i+h+1)=(1/(B:ℝ))^(h+1)/(p:ℝ) := by
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  unfold wgt
  rw [show i+h+1=i+(h+1) by omega,pow_add,←mul_assoc,one_div_pow,
    mul_one_div_cancel (pow_ne_zero _ hB'.ne'),one_mul]
lemma wgt_low (p b i j : ℕ) (hp:0<p) (hb:0<b) (hji : j < i) :
    wgt p (p*b) i j=(b:ℝ)*((p*b:ℕ):ℝ)^(i-j-1) := by
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hB' : ((p*b:ℕ):ℝ)≠0 := by push_cast; exact mul_ne_zero hp' hb'
  have E : ((p*b:ℕ):ℝ)^i=((p*b:ℕ):ℝ)^j*((p*b:ℕ):ℝ)^(i-j-1)*((p*b:ℕ):ℝ) := by
    conv_lhs => rw [show i=j+(i-j-1)+1 by omega,pow_add,pow_add,pow_one]
  unfold wgt
  rw [E,one_div_pow]
  push_cast at hB' ⊢
  field_simp [hp',hb',pow_ne_zero j hB']
  <;> ring
def intRow (p b : ℕ) (g : ℕ→ℕ→ℤ) (i : ℕ) : ℤ :=
  ∑ j∈range i,g i j*(b:ℤ)*((p*b:ℕ):ℤ)^(i-j-1)
def errRow (p B n : ℕ) (g : ℕ→ℕ→ℤ) (i : ℕ) : ℝ :=
  ∑ h∈range (n-i-1),(g i (i+h+1):ℝ)*(1/(B:ℝ))^(h+1)/(p:ℝ)
lemma row_split (p b n i : ℕ) (hp:0<p) (hb:0<b) (hi:i<n) (g : ℕ→ℕ→ℤ) :
    (∑ j∈range n,(g i j:ℝ)*wgt p (p*b) i j)=
      (intRow p b g i:ℝ)+(g i i:ℝ)/(p:ℝ)+errRow p (p*b) n g i := by
  have hB : 0<p*b := Nat.mul_pos hp hb
  let f := fun j : ℕ=>(g i j:ℝ)*wgt p (p*b) i j
  have E : (∑ j∈range n,f j)=(∑ j∈range i,f j)+f i+∑ h∈range (n-i-1),f (i+1+h) := by
    conv_lhs => rw [show n=i+1+(n-i-1) by omega,sum_range_add,sum_range_succ]
  change (∑ j∈range n,f j)=_
  rw [E]
  have low : (∑ j∈range i,f j)=(intRow p b g i:ℝ) := by
    unfold intRow
    push_cast
    apply sum_congr rfl
    intro j hj
    have H := wgt_low p b i j hp hb (mem_range.mp hj)
    dsimp [f]
    rw [H]
    push_cast
    ring
  have mid : f i=(g i i:ℝ)/(p:ℝ) := by dsimp [f]; rw [wgt_eq _ _ _ hB]; ring
  have high : (∑ h∈range (n-i-1),f (i+1+h))=errRow p (p*b) n g i := by
    unfold errRow
    apply sum_congr rfl
    intro h hh
    dsimp [f]
    rw [show i+1+h=i+h+1 by omega,wgt_high _ _ _ _ hB]
    ring
  rw [low,mid,high]
def diagSum (n : ℕ) (g : ℕ→ℕ→ℤ) : ℤ := ∑ i∈range n,g i i
def intSum (p b n : ℕ) (g : ℕ→ℕ→ℤ) : ℤ := ∑ i∈range n,intRow p b g i
def errSum (p B n : ℕ) (g : ℕ→ℕ→ℤ) : ℝ := ∑ i∈range n,errRow p B n g i
lemma code_split (p b n : ℕ) (hp:0<p) (hb:0<b) (g : ℕ→ℕ→ℤ) :
    (∑ i∈range n,∑j∈range n,(g i j:ℝ)*wgt p (p*b) i j)=
      (intSum p b n g:ℝ)+(diagSum n g:ℝ)/(p:ℝ)+errSum p (p*b) n g := by
  unfold intSum diagSum errSum
  push_cast
  rw [sum_div,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i hi=>row_split p b n i hp hb (mem_range.mp hi) g
end
end TriangleArea
