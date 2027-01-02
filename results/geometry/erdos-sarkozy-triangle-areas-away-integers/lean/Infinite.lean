import Core
namespace TriangleArea
open Finset Filter Topology
noncomputable section
def Y (B : ℝ) (i : ℕ) : ℝ := ∑ r∈range i,(1/B)^(r+1)
def X (B : ℝ) (i : ℕ) : ℝ := B^(i+1)
def P (B : ℝ) (i : ℕ) : Pt := (X B i,Y B i)
lemma Y_succ (B : ℝ) (i : ℕ) : Y B (i+1)=Y B i+(1/B)^(i+1) := by simp [Y,sum_range_succ]
lemma Y_nonneg {B : ℝ} (hB:0<B) (i : ℕ) : 0≤Y B i := by unfold Y; positivity
lemma Y_bound {B : ℝ} (hB:1<B) (i : ℕ) : Y B i<1/(B-1) := by
  have hB0 : 0<B := by linarith
  have hne : (1/B:ℝ)≠1 := by intro h; have := (div_eq_iff hB0.ne').mp h; linarith
  have H : Y B i=(1/B)*((1/B)^i-1)/((1/B)-1) := by
    unfold Y
    simp_rw [pow_succ,←sum_mul]
    rw [geom_sum_eq hne]
    ring
  rw [H]
  have hp : 0<(1/B:ℝ)^i := by positivity
  have E : (1/B)*((1/B)^i-1)/((1/B)-1)=(1-(1/B)^i)/(B-1) := by
    have H' : (1/B:ℝ)-1= -(B-1)/B := by field_simp [hB0.ne']; ring
    rw [H']
    field_simp [hB0.ne',sub_ne_zero.mpr hB.ne']
    <;> ring
  rw [E]
  apply div_lt_div_of_pos_right _ (by linarith)
  linarith
lemma scaledY_pair {B : ℝ} (hB:0<B) (i k : ℕ) :
    X B i*(1/B)^(i+k+1)=(1/B)^k := by
  rw [show i+k+1=i+1+k by omega,pow_add,X,←mul_assoc,one_div_pow]
  rw [mul_one_div_cancel (pow_ne_zero _ hB.ne'),one_mul]
lemma scaledY_add {B : ℝ} (hB:0<B) (i k : ℕ) :
    X B i*(Y B (i+k)-Y B i)=∑r∈range k,(1/B)^r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega,Y_succ,sum_range_succ,←ih]
    rw [←scaledY_pair hB i k]
    ring
lemma geom_tail (B : ℝ) (k : ℕ) : (∑r∈range (k+1),(1/B)^r)=1+Y B k := by
  rw [sum_range_succ']
  simp [Y,add_comm]
lemma even_product (b : ℕ) (hb:0<b) (i : ℕ) :
    ∃ z:ℤ, X (2*(b:ℝ)) i*Y (2*(b:ℝ)) i=2*(z:ℝ) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  let B : ℝ := 2*b
  have hB:0<B := by dsimp [B]; positivity
  change ∃ z : ℤ, X B i*Y B i=2*(z:ℝ)
  induction i with
  | zero => exact ⟨0,by simp [Y]⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(b:ℤ)*(2*z+1),?_⟩
    rw [show X B (i+1)=B*X B i by simp [X,pow_succ,mul_comm],Y_succ,mul_assoc,mul_add,hz,
      scaledY_pair hB i 0,pow_zero]
    push_cast
    dsimp [B]
    ring
lemma pair_expansion (b : ℕ) (hb:0<b) {i j : ℕ} (hij:i<j) :
    ∃ z:ℤ, det (P (2*(b:ℝ)) i) (P (2*(b:ℝ)) j)=
      2*(z:ℝ)+1+Y (2*(b:ℝ)) (j-i-1) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  let B : ℝ := 2*b
  have hB:0<B := by dsimp [B]; positivity
  obtain ⟨z,hz⟩ := even_product b hb i
  let k := j-i-1
  have E : j=i+k+1 := by dsimp [k]; omega
  have HX : X B j=X B i*B^(k+1) := by
    rw [E,X,X,show i+k+1+1=i+1+(k+1) by omega,pow_add]
  have HY : X B i*(Y B j-Y B i)=1+Y B k := by
    rw [E,show i+k+1=i+(k+1) by omega,scaledY_add hB,geom_tail]
  refine ⟨z*(1-(2*(b:ℤ))^(k+1)),?_⟩
  simp only [det,P]
  rw [mul_comm (Y (2*(b:ℝ)) i) (X (2*(b:ℝ)) j)]
  change X B i*Y B j-X B j*Y B i =
    2*((z*(1-(2*(b:ℤ))^(k+1)):ℤ):ℝ)+1+Y B k
  rw [HX]
  have hz' : X B i*Y B i = 2*(z:ℝ) := hz
  push_cast
  change _ = 2*((z:ℝ)*(1-B^(k+1)))+1+Y B k
  calc X B i*Y B j-X B i*B^(k+1)*Y B i =
      (X B i*Y B i)*(1-B^(k+1)) + X B i*(Y B j-Y B i) := by ring
    _ = _ := by rw [hz',HY]; ring
theorem infinite_good (b : ℕ) (hb:2≤b) (e : ℝ)
    (he : 1/(2*(b:ℝ)-1)<1/2-e) : Good e (P (2*(b:ℝ))) := by
  have hb0 : 0<b := by omega
  have hb' : (2:ℝ)≤b := by exact_mod_cast hb
  let B : ℝ := 2*b
  have hB : 1<B := by dsimp [B]; linarith
  apply good_sorted
  intro i j k hij hjk
  obtain ⟨u,hu⟩ := pair_expansion b hb0 hij
  obtain ⟨v,hv⟩ := pair_expansion b hb0 hjk
  obtain ⟨w,hw⟩ := pair_expansion b hb0 (hij.trans hjk)
  have he1 := Y_nonneg (show 0<B by linarith) (j-i-1)
  have he2 := Y_nonneg (show 0<B by linarith) (k-j-1)
  have he3 := Y_nonneg (show 0<B by linarith) (k-i-1)
  have hb1 := Y_bound hB (j-i-1)
  have hb2 := Y_bound hB (k-j-1)
  have hb3 := Y_bound hB (k-i-1)
  let d := (Y B (j-i-1)+Y B (k-j-1)-Y B (k-i-1))/2
  have H : signed (P B i) (P B j) (P B k)=1/2+d+((u+v-w:ℤ):ℝ) := by
    unfold signed
    rw [det_rev (P B i) (P B k),hu,hv,hw]
    push_cast
    unfold d
    ring
  change Away e (area (P B i) (P B j) (P B k))
  unfold area
  rw [H]
  apply away_abs
  apply away_shift
  apply half_away
  rw [show 1/2+d-1/2=d by ring,abs_lt]
  change 1/(B-1)<1/2-e at he
  dsimp [d]
  constructor <;> linarith
lemma P_injective {B : ℝ} (hB:1<B) : Function.Injective (P B) := by
  intro i j h
  have hh : B^(i+1)=B^(j+1) := congrArg Prod.fst h
  exact Nat.succ.inj ((pow_right_injective₀ (by linarith : 0<B) hB.ne') hh)
lemma choose_even {e : ℝ} (he : e<1/2) :
    ∃ b : ℕ, 2≤b ∧ 1/(2*(b:ℝ)-1)<1/2-e := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max 2 (1/(1/2-e)+1))
  have hb' : (2:ℝ)<b := (le_max_left _ _).trans_lt hb
  have h : 0<1/2-e := by linarith
  have hh : (1/(1/2-e):ℝ)+1<b := (le_max_right _ _).trans_lt hb
  refine ⟨b,by exact_mod_cast hb'.le,?_⟩
  apply (div_lt_iff₀ (by linarith : 0<2*(b:ℝ)-1)).mpr
  have H := (div_lt_iff₀ h).mp (show (1/(1/2-e):ℝ)<2*(b:ℝ)-1 by linarith)
  simpa [mul_comm] using H
theorem infinite_answer {e : ℝ} (he : e<1/2) :
    ∃ P : ℕ→Pt, Function.Injective P ∧ Good e P := by
  obtain ⟨b,hb,h⟩ := choose_even he
  have hb' : (2:ℝ)≤b := by exact_mod_cast hb
  exact ⟨P (2*(b:ℝ)),P_injective (by linarith),infinite_good b hb e h⟩
end
end TriangleArea
