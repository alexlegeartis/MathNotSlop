import Cells

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

lemma J_unique {a b:ℕ} {s:ℝ} (ha:s∈J a) (hb:s∈J b) : a=b := by
  unfold J at ha hb
  simp only [mem_Ico] at ha hb
  by_contra H
  rcases Nat.lt_or_gt_of_ne H with H|H
  · have C:((a+1:ℕ):ℝ)≤b:=by exact_mod_cast H
    linarith [ha.2,hb.1]
  · have C:((b+1:ℕ):ℝ)≤a:=by exact_mod_cast H
    linarith [hb.2,ha.1]

def witnessSets (p:ℕ) (r:Fin (p+1)) : Set ℝ :=
  ⋃ i:Fin (2^p), if code p i r then J (i.val+1) else ∅

lemma witness_meas (p:ℕ) (r:Fin (p+1)) : MeasurableSet (witnessSets p r) := by
  apply MeasurableSet.iUnion
  intro i
  split
  · exact J_meas _
  · exact MeasurableSet.empty

lemma witness_subset (p:ℕ) (r:Fin (p+1)) : witnessSets p r⊆box (2^p) := by
  intro s hs
  obtain ⟨i,hi⟩:=mem_iUnion.mp hs
  split at hi
  · exact J_subset_box i.isLt hi
  · simp at hi

lemma word_on_J (p:ℕ) (i:Fin (2^p)) {s:ℝ} (hs:s∈J (i.val+1)) :
    word (witnessSets p) s=code p i := by
  classical
  funext r
  have E:s∈witnessSets p r ↔ code p i r=true:=by
    constructor
    · intro H
      obtain ⟨j,hj⟩:=mem_iUnion.mp H
      cases hjb:code p j r
      · simp [hjb] at hj
      · simp [hjb] at hj
        have K:=J_unique hs hj
        have e:i=j:=Fin.ext (by omega)
        simpa [e] using hjb
    · intro H
      exact mem_iUnion.mpr ⟨i,by simp [H,hs]⟩
  simp [word,E]

lemma word_on_J0 (p:ℕ) {s:ℝ} (hs:s∈J 0) :
    word (witnessSets p) s=fun _=>false := by
  classical
  funext r
  have H:s∉witnessSets p r:=by
    intro H
    obtain ⟨i,hi⟩:=mem_iUnion.mp H
    split at hi
    · have C:=J_unique hs hi
      omega
    · simp at hi
  simp [word,H]

lemma test_on_J {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin (p+1)→ℝ) (x:Fin (2^p)→ℝ)
    (H:∀ j r,z (mark j) r ^ w j=x j^(2^r.val))
    (i j:Fin (2^p)) {s:ℝ} (hs:s∈J (i.val+1)) :
    test mark w (witnessSets p) z j s=x j^(i.val+1) := by
  rw [test_word,word_on_J p i hs]
  unfold codeval
  simp_rw [H,prod_binary,encode_code]

lemma test_on_J0 {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin (p+1)→ℝ)
    (j:Fin (2^p)) {s:ℝ} (hs:s∈J 0) :
    test mark w (witnessSets p) z j s=1 := by
  simp [test_word,word_on_J0 p hs,codeval]

lemma int_J_const (a:ℕ) (c:ℝ) : ∫ s:ℝ,(J a).indicator (fun _=>c) s=c := by
  rw [integral_indicator_const c (J_meas a)]
  simp [measureReal_def,J_volume]

/-- On each J_i the membership test is an exact power, while J_0 gives 1. -/
lemma moment_witness {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin (p+1)→ℝ) (x:Fin (2^p)→ℝ)
    (H:∀ j r,z (mark j) r ^ w j=x j^(2^r.val)) :
    moment (test mark w (witnessSets p) z)=Matrix.of (fun i j=>x j^(i.val+1)-1) := by
  ext i j
  simp only [moment,Matrix.of_apply]
  have E:(fun s=>g i s * test mark w (witnessSets p) z j s) =
      fun s=>(J (i.val+1)).indicator (fun _=>x j^(i.val+1)) s -
        (J 0).indicator (fun _=>1) s := by
    funext s
    unfold g
    by_cases H1:s∈J (i.val+1) <;> by_cases H0:s∈J 0
    · have C:=J_unique H1 H0
      omega
    · simp [Set.indicator_of_mem H1,Set.indicator_of_notMem H0,test_on_J p mark w z x H i j H1]
    · simp [Set.indicator_of_notMem H1,Set.indicator_of_mem H0,test_on_J0 p mark w z j H0]
    · simp [Set.indicator_of_notMem H1,Set.indicator_of_notMem H0]
  have Hinteg:Integrable ((J (i.val+1)).indicator (fun _ : ℝ=>x j^(i.val+1))) volume:=by
    rw [integrable_indicator_iff (J_meas _)]
    apply integrableOn_const <;> simp [J_volume]
  rw [E,integral_sub Hinteg (integrable_J _),int_J_const,int_J_const]

def shifted {q:ℕ} (A:Fin q→Set ℝ) (t:ℝ) (r:Fin q) : Set ℝ :=
  {s|s-t∈A r}

lemma shifted_meas {q:ℕ} (A:Fin q→Set ℝ) (hA:∀ r,MeasurableSet (A r)) (t:ℝ) :
    ∀ r,MeasurableSet (shifted A t r) := fun r => (hA r).preimage (by fun_prop)

lemma test_shifted_outside {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin (p+1)→ℝ)
    (t:ℝ) (ht:(2^p+1:ℕ)≤t) (j:Fin (2^p)) {s:ℝ} (hs:s∈box (2^p)) :
    test mark w (shifted (witnessSets p) t) z j s=1 := by
  classical
  unfold test
  apply Finset.prod_eq_one
  intro r _
  have hx:s∉shifted (witnessSets p) t r:=by
    intro H
    have H':s-t∈box (2^p):=witness_subset p r H
    unfold box at hs H'
    simp only [mem_Ico] at hs H'
    linarith [hs.2,H'.1]
  simp [hx]

lemma moment_translated_zero {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m)
    (w:Fin (2^p)→ℕ) (z:Fin m→Fin (p+1)→ℝ)
    (t:ℝ) (ht:(2^p+1:ℕ)≤t) :
    (moment (test mark w (shifted (witnessSets p) t) z)).det=0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (⟨0,by positivity⟩:Fin (2^p))
  intro i
  simp only [moment,Matrix.of_apply]
  have E:(fun s=>g i s*test mark w (shifted (witnessSets p) t) z ⟨0,by positivity⟩ s) =
      g i:=by
    funext s
    by_cases hs:s∈box (2^p)
    · rw [test_shifted_outside p mark w z t ht _ hs,mul_one]
    · simp [g_zero_outside i hs]
  rw [E,int_g_zero]

def nodes {k:ℕ} (j:Fin k) : ℝ := (1/2:ℝ)^(2^j.val)

lemma nodes_pos {k:ℕ} (j:Fin k) : 0<nodes j := by unfold nodes; positivity
lemma nodes_lt_one {k:ℕ} (j:Fin k) : nodes j<1 := by
  unfold nodes
  apply pow_lt_one₀ <;> norm_num

lemma nodes_injective (k:ℕ) : Function.Injective (@nodes k) := by
  intro i j H
  apply Fin.ext
  by_contra Hne
  rcases Nat.lt_or_gt_of_ne Hne with Hlt|Hlt
  · have E:2^i.val<2^j.val:=Nat.pow_lt_pow_right (by decide) Hlt
    have F: nodes j<nodes i:=pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) E
    linarith
  · have E:2^j.val<2^i.val:=Nat.pow_lt_pow_right (by decide) Hlt
    have F: nodes i<nodes j:=pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) E
    linarith

lemma witness_nonzero {m:ℕ} (p:ℕ) (mark:Fin (2^p)→Fin m) (w:Fin (2^p)→ℕ)
    (z:Fin m→Fin (p+1)→ℝ)
    (H:∀ j r,z (mark j) r ^ w j=nodes j^(2^r.val)) :
    (moment (test mark w (witnessSets p) z)).det≠0 := by
  rw [moment_witness p mark w z nodes H]
  exact det_power_sub_one nodes (nodes_injective _) (fun j=>(nodes_lt_one j).ne)

end
end MFC

