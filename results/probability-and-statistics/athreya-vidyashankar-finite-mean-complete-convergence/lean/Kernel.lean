import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

abbrev E := ℝ≥0∞
abbrev Weight := ℕ→E
abbrev Kernel := ℕ→ℕ→E

def const (c:E):Weight:=fun _=>c

def ind {α:Type*} (P:α→Prop) (x:α):E:=by
  classical exact if P x then 1 else 0

lemma ind_true {α:Type*} {P:α→Prop} {x:α} (h:P x):ind P x=1:=by
  classical simp [ind,h]
lemma ind_false {α:Type*} {P:α→Prop} {x:α} (h:¬P x):ind P x=0:=by
  classical simp [ind,h]
lemma ind_le_one {α:Type*} (P:α→Prop) (x:α):ind P x≤1:=by
  classical unfold ind; split <;> simp
lemma ind_compl {α:Type*} (P:α→Prop) (x:α):ind P x+ind (fun a=>¬P a) x=1:=by
  classical by_cases h:P x <;> simp [ind,h]

def applyK (P:Kernel) (f:Weight):Weight:=fun k=>∑' l,P k l*f l

lemma app_mono {P Q:Kernel} {f g:Weight} (hP:∀ k l,P k l≤Q k l)
    (hf:∀ l,f l≤g l) (k:ℕ):applyK P f k≤applyK Q g k:=
  ENNReal.tsum_le_tsum (fun l=>mul_le_mul' (hP k l) (hf l))
lemma app_mono_f (P:Kernel) {f g:Weight} (h:∀ l,f l≤g l) (k:ℕ):
    applyK P f k≤applyK P g k:=app_mono (fun _ _=>le_rfl) h k

lemma app_add (P:Kernel) (f g:Weight) (k:ℕ):
    applyK P (fun l=>f l+g l) k=applyK P f k+applyK P g k:=by
  unfold applyK
  simp_rw [mul_add]
  rw [ENNReal.tsum_add]

lemma app_mul (P:Kernel) (c:E) (f:Weight) (k:ℕ):
    applyK P (fun l=>c*f l) k=c*applyK P f k:=by
  unfold applyK
  rw [←ENNReal.tsum_mul_left]
  congr 1; funext l; change P k l * (c*f l)=c*(P k l*f l); ac_rfl

lemma app_add_kernel (P Q:Kernel) (f:Weight) (k:ℕ):
    applyK (fun k l=>P k l+Q k l) f k=applyK P f k+applyK Q f k:=by
  unfold applyK; simp_rw [add_mul]; rw [ENNReal.tsum_add]

lemma app_sum (P:Kernel) {ι:Type*} (s:Finset ι) (f:ι→Weight) (k:ℕ):
    applyK P (fun l=>∑ i∈s,f i l) k=∑ i∈s,applyK P (f i) k:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyK]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [app_add,ih]

lemma app_tsum (P:Kernel) {ι:Type*} (f:ι→Weight) (k:ℕ):
    applyK P (fun l=>∑' i,f i l) k=∑' i,applyK P (f i) k:=by
  unfold applyK
  simp_rw [←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

lemma app_zero (P:Kernel) (k:ℕ):applyK P (const 0) k=0:=by simp [applyK,const]

def Stochastic (P:Kernel):Prop:=∀ k,∑' l,P k l=1

lemma app_const (P:Kernel) (hP:Stochastic P) (c:E) (k:ℕ):
    applyK P (const c) k=c:=by
  unfold applyK const
  rw [ENNReal.tsum_mul_right,hP k,one_mul]
lemma app_one (P:Kernel) (hP:Stochastic P) (k:ℕ):applyK P (const 1) k=1:=
  app_const P hP 1 k

def restrictK (P:Kernel) (A:ℕ→ℕ→Prop):Kernel:=fun k l=>P k l*ind (A k) l

lemma restrict_le (P:Kernel) (A:ℕ→ℕ→Prop) (k l:ℕ):restrictK P A k l≤P k l:=by
  unfold restrictK
  simpa using mul_le_mul' (le_refl (P k l)) (ind_le_one (A k) l)
lemma restrict_true (P:Kernel) (A:ℕ→ℕ→Prop) (k l:ℕ) (h:A k l):
    restrictK P A k l=P k l:=by simp [restrictK,ind_true h]
lemma restrict_false (P:Kernel) (A:ℕ→ℕ→Prop) (k l:ℕ) (h:¬A k l):
    restrictK P A k l=0:=by simp [restrictK,ind_false h]

lemma splitK (P:Kernel) (A:ℕ→ℕ→Prop) (f:Weight) (k:ℕ):
    applyK (restrictK P A) f k+applyK (restrictK P (fun i j=>¬A i j)) f k=applyK P f k:=by
  rw [←app_add_kernel]
  have he:(fun i j=>restrictK P A i j+restrictK P (fun i j=>¬A i j) i j)=P:=by
    funext i j
    rw [restrictK,restrictK,←mul_add,ind_compl,mul_one]
  rw [he]

lemma restrict_app_le (P:Kernel) (A:ℕ→ℕ→Prop) (f:Weight) (k:ℕ):
    applyK (restrictK P A) f k≤applyK P f k:=
  app_mono (restrict_le P A) (fun _=>le_rfl) k

/-- n-step forward expectation operator on nonnegative rewards. -/
def iterateK (P:Kernel) (f:Weight):ℕ→Weight
  | 0=>f
  | n+1=>applyK P (iterateK P f n)

lemma iterate_mono (P:Kernel) {f g:Weight} (h:∀ k,f k≤g k) (n k:ℕ):
    iterateK P f n k ≤ iterateK P g n k:=by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih => exact app_mono_f P ih k

lemma iterate_const (P:Kernel) (hP:Stochastic P) (f:E) (n k:ℕ):
    iterateK P (const f) n k=f:=by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change applyK P (iterateK P (const f) n) k=f
    have he:iterateK P (const f) n=const f:=funext ih
    rw [he,app_const P hP]

/-- Finite-horizon expected cumulative reward, proving the same
identities for *all* deterministic initial populations. -/
def reward (P:Kernel) (g:Weight):ℕ→Weight
  | 0=>const 0
  | n+1=>fun k=>g k+applyK P (reward P g n) k

lemma reward_mono (P:Kernel) {f g:Weight} (h:∀ k,f k≤g k) (n k:ℕ):
    reward P f n k≤reward P g n k:=by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact add_le_add (h k) (app_mono_f P ih k)

lemma reward_mul (P:Kernel) (c:E) (g:Weight) (n k:ℕ):
    reward P (fun k=>c*g k) n k=c*reward P g n k:=by
  induction n generalizing k with
  | zero => simp [reward,const]
  | succ n ih =>
    simp only [reward]
    have he:reward P (fun k=>c*g k) n=(fun k=>c*reward P g n k):=funext ih
    rw [he,app_mul,mul_add]

lemma reward_tsum (P:Kernel) {ι:Type*} (g:ι→Weight) (n k:ℕ):
    reward P (fun k=>∑' i,g i k) n k=∑' i,reward P (g i) n k:=by
  induction n generalizing k with
  | zero => simp [reward,const]
  | succ n ih =>
    simp only [reward]
    have he:reward P (fun k=>∑' i,g i k) n=(fun k=>∑' i,reward P (g i) n k):=funext ih
    rw [he,app_tsum,ENNReal.tsum_add]

lemma reward_eq_sum (P:Kernel) (g:Weight) (n k:ℕ):
    reward P g n k=∑ i∈Finset.range n,iterateK P g i k:=by
  induction n generalizing k with
  | zero => simp [reward,const]
  | succ n ih =>
    simp only [reward]
    have he:reward P g n=(fun k=>∑ i∈Finset.range n,iterateK P g i k):=funext ih
    rw [he,app_sum,Finset.sum_range_succ']
    change g k+_=_+g k
    exact add_comm _ _

#print axioms reward_eq_sum
#print axioms reward_tsum
end Branching
