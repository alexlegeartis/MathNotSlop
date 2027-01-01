import MetricProperties
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.OfFn
namespace LowerAssouad
open Set Filter
open scoped BigOperators Topology
noncomputable section

def pref (f : ℕ → Digit) (k : ℕ) : Word := List.ofFn (fun i : Fin k => f i.val)
@[simp] theorem prefix_length (f : ℕ → Digit) (k : ℕ) : (pref f k).length=k := by simp [pref]

theorem prefix_take (f : ℕ → Digit) {j k : ℕ} (h : j≤k) :
    (pref f k).take j=pref f j := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [pref]

theorem prefix_succ (f : ℕ → Digit) (k : ℕ) : pref f (k+1)=pref f k++[f k] := by
  unfold pref
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem prefix_congr (f g : ℕ → Digit) (k : ℕ) :
    pref f k=pref g k ↔ ∀ i<k, f i=g i := by
  constructor
  · intro hh i hi
    have h := congrArg (fun w : Word => w[i]!) hh
    simpa [pref, getElem!_pos, hi] using h
  · intro H
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa [pref] using H i (by simpa using hi)

/-- All and only the permitted infinite digit rays. -/
def Ray := {f : ℕ → Digit // ∀ k, valid root (pref f k)}

def term (f : ℕ → Digit) (i : ℕ) : ℝ := 2*(f i).val*scale (i+1)

theorem term_summable (f : ℕ→Digit) : Summable (term f) := by
  have H : Summable (fun n : ℕ => (1/5:ℝ)^n) := summable_geometric_of_abs_lt_one (by norm_num)
  apply Summable.of_nonneg_of_le (f:=fun n : ℕ => 4*(1/5:ℝ)^n) (fun i => by unfold term; exact mul_nonneg (by positivity) (scale_pos (i+1)).le) ?_ (H.mul_left 4)
  intro i
  have h : ((f i).val:ℝ)≤2 := by exact_mod_cast (show (f i).val≤2 from by have := (f i).isLt; omega)
  have hp := scale_pos i
  rw [term,scale_succ]
  change 2*↑(f i).val*((1/5:ℝ)^i/5) ≤ 4*(1/5:ℝ)^i
  change 0<(1/5:ℝ)^i at hp
  nlinarith

theorem lo_prefix_sum (f : ℕ→Digit) (k : ℕ) :
    lo (pref f k)=∑ i∈Finset.range k,term f i := by
  induction k with
  | zero => simp [pref,lo]
  | succ k ih =>
    rw [prefix_succ,lo_append,ih,Finset.sum_range_succ,prefix_length,term,scale_succ]
    simp [lo]
    ring

def code (f : ℕ→Digit) : ℝ := ∑' i, term f i

theorem lo_prefix_tendsto (f : ℕ→Digit) :
    Tendsto (fun k => lo (pref f k)) atTop (𝓝 (code f)) := by
  simpa only [lo_prefix_sum,code] using (term_summable f).hasSum.tendsto_sum_nat

theorem code_mem_interval (f : ℕ→Digit) (k : ℕ) : code f∈interval (pref f k) := by
  have hclosed : IsClosed (interval (pref f k)) := isClosed_Icc
  apply hclosed.mem_of_tendsto (lo_prefix_tendsto f)
  filter_upwards [eventually_ge_atTop k] with j hj
  have hpart : pref f j=pref f k++(pref f j).drop k := by
    nth_rw 1 [← List.take_append_drop k (pref f j)]
    rw [prefix_take f hj]
  rw [hpart]
  exact interval_nested _ _ (interval_lo _)

theorem code_mem_F (f : Ray) : code f.val∈F := by
  apply Set.mem_iInter.mpr
  intro k
  exact Set.mem_iUnion.mpr ⟨pref f.val k,Set.mem_iUnion.mpr
    ⟨mem_desc.mpr ⟨prefix_length _ _,f.property k⟩, code_mem_interval _ _⟩⟩

def encode (f : Ray) : F := ⟨code f.val,code_mem_F f⟩

def wordAt (x : F) (k : ℕ) : Word := Classical.choose (F_level x.property k)

theorem wordAt_spec (x : F) (k : ℕ) :
    wordAt x k∈desc root k ∧ x∈cyl (wordAt x k) :=
  Classical.choose_spec (F_level x.property k)

@[simp] theorem wordAt_length (x : F) (k : ℕ) : (wordAt x k).length=k :=
  (mem_desc.mp (wordAt_spec x k).1).1

theorem unique_word (x : F) {v w : Word} (hl : v.length=w.length)
    (hv : x∈cyl v) (hw : x∈cyl w) : v=w := by
  by_contra h
  have H := cyl_sep hl h hv hw
  rw [dist_self] at H
  exact (not_lt_of_ge H (scale_pos _)).elim

theorem wordAt_take (x : F) {j k : ℕ} (h : j≤k) :
    (wordAt x k).take j=wordAt x j := by
  apply unique_word x
  · simp [h]
  · have H := wordAt_spec x k |>.2
    nth_rw 1 [← List.take_append_drop j (wordAt x k)] at H
    exact cyl_nested _ _ H
  · exact (wordAt_spec x j).2

def digitAt (x : F) (i : ℕ) : Digit :=
  (wordAt x (i+1))[i]'(by simp)

theorem prefix_digitAt (x : F) (k : ℕ) : pref (digitAt x) k=wordAt x k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hik : i+1≤k := by simpa using hi
    have H := wordAt_take x hik
    have hlen : i<((wordAt x k).take (i+1)).length := by simp [hik]
    have H' := congrArg (fun w : Word => w[i]!) H
    have hlen2 : i<(wordAt x (i+1)).length := by simp
    rw [getElem!_pos ((wordAt x k).take (i+1)) i hlen, getElem!_pos (wordAt x (i+1)) i hlen2, List.getElem_take] at H'
    simpa [pref,digitAt] using H'.symm

def decode (x : F) : Ray := ⟨digitAt x,by
  intro k
  rw [prefix_digitAt]
  exact (mem_desc.mp (wordAt_spec x k).1).2⟩

theorem encode_decode (x : F) : encode (decode x)=x := by
  apply Subtype.ext
  by_contra h
  have hd : 0<dist (encode (decode x)) x := dist_pos.mpr (fun he => h (congrArg Subtype.val he))
  obtain ⟨k,hk⟩ := scale_small hd
  have H := code_mem_interval (digitAt x) k
  rw [prefix_digitAt] at H
  have hh : encode (decode x)∈cyl (wordAt x k) := H
  have H' := cyl_diam hh (wordAt_spec x k).2
  rw [wordAt_length] at H'
  exact (not_lt_of_ge H' hk).elim

theorem decode_encode (f : Ray) : decode (encode f)=f := by
  apply Subtype.ext
  funext i
  have H : pref f.val (i+1)=wordAt (encode f) (i+1) := by
    apply unique_word (encode f)
    · simp
    · exact code_mem_interval _ _
    · exact (wordAt_spec _ _).2
  have H' := (prefix_congr (digitAt (encode f)) f.val (i+1)).mp
    ((prefix_digitAt _ _).trans H.symm)
  exact H' i (by omega)

def codingEquiv : Ray ≃ F := ⟨encode,decode,decode_encode,encode_decode⟩

#print axioms code_mem_F
#print axioms codingEquiv
end
end LowerAssouad
