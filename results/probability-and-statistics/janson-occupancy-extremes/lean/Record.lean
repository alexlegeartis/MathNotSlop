import Product
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

/-- 0 encodes unrevealed; k+1 encodes the revealed exact value k. -/
def oneRec (a : ℝ≥0∞) (r : DLaw ℕ) : ℕ→ℝ≥0∞
  | 0 => 1-a
  | k+1 => a*r k

theorem tsum_nat_head (f : ℕ→ℝ≥0∞) : (∑' k,f k)=f 0+∑' k,f (k+1) := by
  let e : ℕ ≃ ↥(({0}:Finset ℕ):Set ℕ)ᶜ :=
    { toFun := fun k => ⟨k+1,by simp⟩
      invFun := fun k => k.val-1
      left_inv := by intro k; simp
      right_inv := by
        intro k
        apply Subtype.ext
        have H : k.val≠0 := by simpa using k.property
        change k.val-1+1=k.val
        omega }
  have E := e.tsum_eq (fun k : ↥(({0}:Finset ℕ):Set ℕ)ᶜ => f k)
  change (∑' k : ℕ,f (k+1))=(∑' k : ↥(({0}:Finset ℕ):Set ℕ)ᶜ,f k) at E
  have H := ENNReal.sum_add_tsum_compl ({0}:Finset ℕ) f
  simp only [Finset.sum_singleton] at H
  rw [E]
  exact H.symm

def recLaw (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) : DLaw ℕ := by
  refine ⟨oneRec a r,?_⟩
  rw [tsum_nat_head]
  simp only [oneRec,ENNReal.tsum_mul_left,r.total,mul_one]
  exact tsub_add_cancel_of_le ha

def jMass (a : ℝ≥0∞) (r q : DLaw ℕ) (z x : ℕ) : ℝ≥0∞ :=
  match z with
  | 0 => (1-a)*q x
  | k+1 => if x=k then a*r k else 0

theorem jMass_totalRec (a : ℝ≥0∞) (r q : DLaw ℕ) (z : ℕ) :
    (∑' x,jMass a r q z x)=oneRec a r z := by
  cases z with
  | zero => simp [jMass,oneRec,ENNReal.tsum_mul_left,q.total]
  | succ z =>
    rw [tsum_eq_single z]
    · simp [jMass,oneRec]
    · intro x hx; simp [jMass,hx]

def joint (a : ℝ≥0∞) (ha : a≤1) (r q : DLaw ℕ) : DLaw (ℕ×ℕ) := by
  refine ⟨fun zx => jMass a r q zx.1 zx.2,?_⟩
  rw [ENNReal.tsum_prod']
  simp_rw [jMass_totalRec]
  exact (recLaw a ha r).total

theorem joint_fst (a : ℝ≥0∞) (ha : a≤1) (r q : DLaw ℕ) :
    push (joint a ha r q) Prod.fst=recLaw a ha r := by
  classical
  apply DLaw.ext; intro z
  change (∑' zx : ℕ×ℕ,@ite ℝ≥0∞ (zx.1=z) (Classical.propDecidable _) (jMass a r q zx.1 zx.2) 0)=oneRec a r z
  rw [ENNReal.tsum_prod']
  rw [tsum_eq_single z]
  · simpa using jMass_totalRec a r q z
  · intro y hy; simp [hy]

theorem joint_snd_mass (a : ℝ≥0∞) (ha : a≤1) (r q : DLaw ℕ) (x : ℕ) :
    push (joint a ha r q) Prod.snd x=(1-a)*q x+a*r x := by
  classical
  change (∑' zx : ℕ×ℕ,@ite ℝ≥0∞ (zx.2=x) (Classical.propDecidable _) (jMass a r q zx.1 zx.2) 0)=_
  rw [ENNReal.tsum_prod']
  have E (z : ℕ) : (∑' y : ℕ,@ite ℝ≥0∞ (y=x) (Classical.propDecidable _) (jMass a r q z y) 0)=jMass a r q z x := by
    rw [tsum_eq_single x]
    · simp
    · intro y hy; simp [hy]
  calc
    (∑' z : ℕ, ∑' y : ℕ, @ite ℝ≥0∞ (y=x) (Classical.propDecidable _) (jMass a r q z y) 0) = ∑' z,jMass a r q z x := tsum_congr E
    _ = _ := by
      rw [tsum_nat_head]
      simp only [jMass]
      rw [tsum_eq_single x]
      · simp
      · intro k hk; simp [Ne.symm hk]

structure Revelation (p : DLaw ℕ) (a : ℝ≥0∞) where
  low : DLaw ℕ
  high : DLaw ℕ
  cutoff : ℕ
  pos : 0<a
  lt_one : a<1
  mixture : ∀ k,p k=(1-a)*low k+a*high k
  low_support : ∀ k, cutoff<k → low k=0
  high_support : ∀ k,k<cutoff → high k=0

def markedLaw {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) : DLaw (ℕ×ℕ) :=
  joint a s.lt_one.le s.high s.low

def recordMap {n : ℕ} (x : Fin n→ℕ×ℕ) : Fin n→ℕ := fun i => (x i).1
def valueMap {n : ℕ} (x : Fin n→ℕ×ℕ) : Fin n→ℕ := fun i => (x i).2

theorem mark_values {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n : ℕ) :
    push (iid (markedLaw s) n) valueMap = iid p n := by
  unfold valueMap
  rw [iid_push]
  congr 1
  apply DLaw.ext; intro x
  rw [markedLaw,joint_snd_mass,← s.mixture]

theorem mark_records {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n : ℕ) :
    push (iid (markedLaw s) n) recordMap=iid (recLaw a s.lt_one.le s.high) n := by
  unfold recordMap
  rw [iid_push,markedLaw,joint_fst]

def revealedCount {n : ℕ} (z : Fin n→ℕ) : ℕ := ∑ i,if z i=0 then 0 else 1
def revealedSum {n : ℕ} (z : Fin n→ℕ) : ℕ := ∑ i,(z i-1)
def missingCount {n : ℕ} (z : Fin n→ℕ) : ℕ := ∑ i,if z i=0 then 1 else 0

theorem counts_add {n : ℕ} (z : Fin n→ℕ) : revealedCount z+missingCount z=n := by
  unfold revealedCount missingCount
  rw [← sum_add_distrib]
  have H (i : Fin n) : ((if z i=0 then 0 else 1)+(if z i=0 then 1 else 0):ℕ)=1 := by split_ifs <;> simp
  simp [H]

theorem missing_cons {n : ℕ} (z : ℕ) (zs : Fin n→ℕ) :
    missingCount (Fin.cons z zs)=(if z=0 then 1 else 0)+missingCount zs := by unfold missingCount; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ]

theorem revealed_cons {n : ℕ} (z : ℕ) (zs : Fin n→ℕ) :
    revealedSum (Fin.cons z zs)=z-1+revealedSum zs := by unfold revealedSum; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ]

def recJointSum (a : ℝ≥0∞) (r q : DLaw ℕ) {n : ℕ} (z : Fin n→ℕ) (m : ℕ) : ℝ≥0∞ :=
  ∑' x : Fin n→ℕ,if sumValue x=m then ∏ i : Fin n,jMass a r q (z i) (x i) else 0

theorem recJointSum_cons (a : ℝ≥0∞) (r q : DLaw ℕ) {n : ℕ} (z : ℕ) (zs : Fin n→ℕ) (m : ℕ) :
    recJointSum a r q (Fin.cons z zs) m = ∑' k : ℕ, if k≤m then jMass a r q z k * recJointSum a r q zs (m-k) else 0 := by
  classical
  unfold recJointSum
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq,ENNReal.tsum_prod']
  change (∑' k : ℕ,∑' x : Fin n→ℕ,if sumValue (Fin.cons k x)=m then ∏ i,jMass a r q (@Fin.cons n (fun _=>ℕ) z zs i) (@Fin.cons n (fun _=>ℕ) k x i) else 0)=_
  apply tsum_congr; intro k
  by_cases hk:k≤m
  · simp only [hk,if_true,sumValue_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have E (x : Fin n→ℕ) : (if k+sumValue x=m then jMass a r q z k*(∏ i,jMass a r q (zs i) (x i)) else 0)=
        jMass a r q z k*(if sumValue x=m-k then ∏ i,jMass a r q (zs i) (x i) else 0) := by
      have hh : k+sumValue x=m ↔ sumValue x=m-k := by omega
      simp only [hh]; split_ifs <;> simp
    simp_rw [E,ENNReal.tsum_mul_left]
  · simp only [hk,if_false,sumValue_cons]
    have E (x : Fin n→ℕ) : ¬k+sumValue x=m := by omega
    simp [E]
end
end Janson

