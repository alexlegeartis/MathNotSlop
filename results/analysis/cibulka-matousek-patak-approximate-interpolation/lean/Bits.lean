import Data
noncomputable section
open Finset
open scoped BigOperators
namespace CMP

/-- A rational fits in B magnitude bits, allowing unreduced signed witnesses.
Reducing a fraction cannot increase these bounds. -/
def Fits (q:ℚ) (B:ℕ) : Prop :=
  ∃ a b:ℤ, b≠0 ∧ |a|≤(2:ℤ)^B ∧ |b|≤(2:ℤ)^B ∧ q=(a:ℚ)/(b:ℚ)

lemma Fits.mono {q:ℚ} {B C:ℕ} (h:Fits q B) (hle:B≤C) : Fits q C := by
  obtain ⟨a,b,hn,ha,hb,hq⟩:=h
  have hh:(2:ℤ)^B≤2^C:=pow_le_pow_right₀ (by norm_num) hle
  exact ⟨a,b,hn,ha.trans hh,hb.trans hh,hq⟩

lemma fits_zero : Fits 0 0 := by
  refine ⟨0,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma fits_one : Fits 1 0 := by
  refine ⟨1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma fits_int {a:ℤ} {B:ℕ} (h:|a|≤2^B) : Fits (a:ℚ) B := by
  refine ⟨a,1,by norm_num,h,?_,by simp⟩
  simpa using (one_le_pow₀ (show (1:ℤ)≤2 by norm_num) (n:=B))
lemma fits_nat (n:ℕ) : Fits (n:ℚ) n := by
  have h:n≤2^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
        rw [pow_succ]
        have hn:0<(2:ℕ)^n:=by positivity
        omega
  have hh:|(n:ℤ)|≤(2:ℤ)^n:=by exact_mod_cast h
  exact_mod_cast fits_int hh

lemma Fits.neg {q:ℚ} {B:ℕ} (h:Fits q B) : Fits (-q) B := by
  obtain ⟨a,b,hb,ha,hbb,rfl⟩:=h
  exact ⟨-a,b,hb,by simpa using ha,hbb,by push_cast; ring⟩
lemma Fits.abs {q:ℚ} {B:ℕ} (h:Fits q B) : Fits |q| B := by
  by_cases hq:0≤q
  · simpa [abs_of_nonneg hq] using h
  · simpa [abs_of_neg (lt_of_not_ge hq)] using h.neg

lemma Fits.mul {q r:ℚ} {B C:ℕ} (h:Fits q B) (h':Fits r C) : Fits (q*r) (B+C) := by
  obtain ⟨a,b,hb,ha,hbb,rfl⟩:=h
  obtain ⟨c,d,hd,hc,hdd,rfl⟩:=h'
  refine ⟨a*c,b*d,mul_ne_zero hb hd,?_,?_,?_⟩
  · rw [abs_mul,pow_add]; exact mul_le_mul ha hc (abs_nonneg _) (by positivity)
  · rw [abs_mul,pow_add]; exact mul_le_mul hbb hdd (abs_nonneg _) (by positivity)
  · push_cast; ring

lemma Fits.inv {q:ℚ} {B:ℕ} (h:Fits q B) : Fits q⁻¹ B := by
  by_cases hq:q=0
  · rw [hq,inv_zero]; exact fits_zero.mono (Nat.zero_le _)
  obtain ⟨a,b,hb,ha,hbb,rfl⟩:=h
  have han:a≠0:=by intro haz; apply hq; simp [haz]
  refine ⟨b,a,han,hbb,ha,?_⟩
  rw [inv_div]

lemma Fits.div {q r:ℚ} {B C:ℕ} (h:Fits q B) (h':Fits r C) : Fits (q/r) (B+C) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

lemma Fits.add {q r:ℚ} {B C:ℕ} (h:Fits q B) (h':Fits r C) : Fits (q+r) (B+C+1) := by
  obtain ⟨a,b,hb,ha,hbb,rfl⟩:=h
  obtain ⟨c,d,hd,hc,hdd,rfl⟩:=h'
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_,?_,?_⟩
  · have h1:|a*d|≤(2:ℤ)^(B+C):=by rw [abs_mul,pow_add]; exact mul_le_mul ha hdd (abs_nonneg _) (by positivity)
    have h2:|c*b|≤(2:ℤ)^(B+C):=by rw [mul_comm c b,abs_mul,pow_add]; exact mul_le_mul hbb hc (abs_nonneg _) (by positivity)
    have ht:=abs_add_le (a*d) (c*b)
    rw [pow_succ]
    linarith
  · rw [abs_mul,pow_succ,pow_add]
    have ht:=mul_le_mul hbb hdd (abs_nonneg _) (show (0:ℤ)≤2^B by positivity)
    nlinarith [show (0:ℤ)≤2^B*2^C by positivity]
  · have hbq:(b:ℚ)≠0:=by exact_mod_cast hb
    have hdq:(d:ℚ)≠0:=by exact_mod_cast hd
    push_cast
    field_simp

lemma Fits.sub {q r:ℚ} {B C:ℕ} (h:Fits q B) (h':Fits r C) : Fits (q-r) (B+C+1) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Fits.pow {q:ℚ} {B:ℕ} (h:Fits q B) (p:ℕ) : Fits (q^p) (p*B) := by
  induction p with
  | zero=>simpa using fits_one
  | succ p ih=>rw [pow_succ,Nat.succ_mul]; exact ih.mul h

lemma fits_sum {ι:Type*} (s:Finset ι) (f:ι→ℚ) (B:ℕ)
    (h:∀ j∈s,Fits (f j) B) : Fits (∑ j∈s,f j) (s.card*(B+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using fits_zero
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have hs:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    have hh:=(h a (Finset.mem_insert_self _ _)).add hs
    convert hh using 1 <;> omega

lemma fits_prod {ι:Type*} (s:Finset ι) (f:ι→ℚ) (B:ℕ)
    (h:∀ j∈s,Fits (f j) B) : Fits (∏ j∈s,f j) (s.card*B) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using fits_one
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have hs:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    have hh:=(h a (Finset.mem_insert_self _ _)).mul hs
    convert hh using 1 <;> omega

def dBits (n B:ℕ) : ℕ := (n+1)*(2*B+1)

lemma fits_D {m k B:ℕ} {x:QV (m+k)} (h:∀ i,Fits (x i) B) (i:Fin m) (j:Fin (m+k)) :
    Fits (D x i j) (dBits (m+k) B) := by
  classical
  rw [D_formula]
  split
  · have hnum: Fits (x (right i)-x (left i)) (2*B+1):=by simpa [two_mul] using (h (right i)).sub (h (left i))
    have hden:Fits (denom x i j) ((m+k)*(2*B+1)) := by
      unfold denom
      apply (fits_prod _ _ (2*B+1) (fun l _=>by simpa [two_mul] using (h j).sub (h l))).mono
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hb:=hnum.div hden
    unfold dBits
    convert hb using 1 <;> ring
  · exact fits_zero.mono (Nat.zero_le _)

lemma fits_qdot {n B C:ℕ} (v w:QV n) (hv:∀ j,Fits (v j) B) (hw:∀ j,Fits (w j) C) :
    Fits (∑ j,v j*w j) (n*(B+C+1)) := by
  simpa using fits_sum Finset.univ (fun j=>v j*w j) (B+C) (fun j _=>(hv j).mul (hw j))

#print axioms fits_D
#print axioms fits_qdot
end CMP
