import Record
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def expect {α : Type*} (p : DLaw α) (f : α→ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x*f x

theorem expect_mono {α : Type*} (p : DLaw α) {f g : α→ℝ≥0∞} (h : ∀ x,f x≤g x) :
    expect p f≤expect p g := ENNReal.tsum_le_tsum (fun x => mul_le_mul_right (h x) (p x))

theorem expect_const {α : Type*} (p : DLaw α) (c : ℝ≥0∞) : expect p (fun _=>c)=c := by
  unfold expect; rw [ENNReal.tsum_mul_right,p.total,one_mul]

theorem expect_add {α : Type*} (p : DLaw α) (f g : α→ℝ≥0∞) :
    expect p (fun x => f x+g x)=expect p f+expect p g := by
  unfold expect; simp_rw [mul_add,ENNReal.tsum_add]

theorem expect_mul_const {α : Type*} (p : DLaw α) (f : α→ℝ≥0∞) (c : ℝ≥0∞) :
    expect p (fun x => c*f x)=c*expect p f := by
  unfold expect
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro x; change p x*(c*f x)=c*(p x*f x); ac_rfl

theorem expect_sum {α ι : Type*} (p : DLaw α) (s : Finset ι) (f : ι→α→ℝ≥0∞) :
    expect p (fun x => ∑ i∈s,f i x)=∑ i∈s,expect p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect]
  | insert i s hi ih =>
    simp_rw [sum_insert hi,expect_add,ih]

theorem expect_push {α β : Type*} (p : DLaw α) (f : α→β) (g : β→ℝ≥0∞) :
    expect (push p f) g=expect p (g∘f) := by
  classical
  unfold expect
  change (∑' y : β,(∑' x,if f x=y then p x else 0)*g y)=∑' x,p x*g (f x)
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro x
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy; simp [Ne.symm hy]

theorem expect_coord {α : Type*} (p : DLaw α) (n : ℕ) (i : Fin n) (f : α→ℝ≥0∞) :
    expect (iid p n) (fun x=>f (x i))=expect p f := by
  have H : push (iid p n) (fun x=>x i)=p := by
    apply DLaw.ext; intro z
    rw [← prob_single _ z,push_prob]
    change (iid p n).prob {x | x i∈({z}:Set α)}=p z
    rw [iid_coord,prob_single]
  calc
    _ = expect (push (iid p n) (fun x=>x i)) f := (expect_push _ _ _).symm
    _ = _ := congrArg (fun q : DLaw α=>expect q f) H

theorem expect_iid_sum {α : Type*} (p : DLaw α) (n : ℕ) (f : α→ℝ≥0∞) :
    expect (iid p n) (fun x=>∑ i,f (x i))=(n:ℝ≥0∞)*expect p f := by
  rw [expect_sum]
  simp [expect_coord,nsmul_eq_mul]

theorem expect_iid_prod {α : Type*} (p : DLaw α) (n : ℕ) (f : α→ℝ≥0∞) :
    expect (iid p n) (fun x=>∏ i,f (x i))=(expect p f)^n := by
  induction n with
  | zero => simp [expect,iid,iidMass]
  | succ n ih =>
    unfold expect at *
    change (∑' x : Fin (n+1)→α,iidMass p x*(∏ i,f (x i)))=_
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq,ENNReal.tsum_prod']
    change (∑' a : α,∑' x : Fin n→α,iidMass p (Fin.cons a x)*(∏ i,f (@Fin.cons n (fun _=>α) a x i)))=_
    simp only [iidMass_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have E (a : α) (x : Fin n→α) : (p a*iidMass p x)*(f a*∏ i,f (x i))=
        (p a*f a)*(iidMass p x*∏ i,f (x i)) := by ac_rfl
    simp_rw [E,ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    change (∑' a : α,p a*f a)*(∑' x : Fin n→α,iidMass p x*∏ i,f (x i))=_
    rw [show (∑' x : Fin n→α,iidMass p x*∏ i,f (x i))=(∑' x : α,p x*f x)^n from ih]
    rw [pow_succ,mul_comm]

theorem markov_prob {α : Type*} (p : DLaw α) (f : α→ℝ≥0∞) {b : ℝ≥0∞} (hb : b≠0) (hb' : b≠⊤) :
    p.prob {x | b≤f x}≤expect p f/b := by
  classical
  apply (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hb')).mpr
  unfold DLaw.prob expect
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases h : b≤f x
  · simp only [Set.mem_setOf_eq,h,if_true]
    exact mul_le_mul_right h _
  · simp [h]

theorem rec_count_one (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) :
    expect (recLaw a ha r) (fun z=>if z=0 then 0 else 1)=a := by
  unfold expect
  change (∑' z : ℕ,oneRec a r z*(if z=0 then 0 else 1))=a
  rw [tsum_nat_head]
  simp [oneRec,ENNReal.tsum_mul_left,r.total]

theorem rec_sum_one (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) :
    expect (recLaw a ha r) (fun z=>(z-1:ℕ))=a*meanE r := by
  unfold expect meanE
  change (∑' z : ℕ,oneRec a r z*((z-1:ℕ):ℝ≥0∞))=_
  rw [tsum_nat_head]
  simp only [oneRec,Nat.zero_sub,Nat.cast_zero,mul_zero,zero_add,Nat.add_sub_cancel]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro z; ac_rfl

theorem record_count_mean (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) (n : ℕ) :
    expect (iid (recLaw a ha r) n) (fun z=>(revealedCount z:ℝ≥0∞))=(n:ℝ≥0∞)*a := by
  have E (z : Fin n→ℕ) : (revealedCount z:ℝ≥0∞)=∑ i,if z i=0 then 0 else 1 := by
    unfold revealedCount
    push_cast
    apply sum_congr rfl; intro i _; split_ifs <;> simp
  rw [show (fun z : Fin n→ℕ => (revealedCount z:ℝ≥0∞))=(fun z=>∑ i,if z i=0 then (0:ℝ≥0∞) else 1) from funext E]
  have H := expect_iid_sum (recLaw a ha r) n (fun z : ℕ => if z=0 then (0:ℝ≥0∞) else 1)
  rw [rec_count_one] at H
  exact H

theorem record_sum_mean (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) (n : ℕ) :
    expect (iid (recLaw a ha r) n) (fun z=>(revealedSum z:ℝ≥0∞))=(n:ℝ≥0∞)*a*meanE r := by
  have E (z : Fin n→ℕ) : (revealedSum z:ℝ≥0∞)=∑ i,((z i-1:ℕ):ℝ≥0∞) := by
    unfold revealedSum; push_cast; rfl
  rw [show (fun z : Fin n→ℕ => (revealedSum z:ℝ≥0∞))=(fun z=>∑ i,((z i-1:ℕ):ℝ≥0∞)) from funext E]
  have H := expect_iid_sum (recLaw a ha r) n (fun z : ℕ => ((z-1:ℕ):ℝ≥0∞))
  rw [rec_sum_one] at H
  simpa [mul_assoc] using H

end
end Janson

