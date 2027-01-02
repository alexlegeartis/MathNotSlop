import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace PS
variable {S : Type*}

def next (step : S→Bool→S) (g : S→ℝ) (s : S) : ℝ :=
  (g (step s false)+g (step s true))/2

def avg (step : S→Bool→S) (g : S→ℝ) : ℕ → S→ℝ
  | 0 => g
  | n+1 => next step (avg step g n)

def live (hit : S→Prop) (s : S) : ℝ := if hit s then 0 else 1

theorem avg_succ_after (step : S→Bool→S) (g : S→ℝ) (n : ℕ) (s : S) :
    avg step g (n+1) s=avg step (next step g) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change next step (avg step g (n+1)) s = next step (avg step (next step g) n) s
    unfold next; rw [ih,ih] <;> rfl

theorem avg_sub (step : S→Bool→S) (g h : S→ℝ) (n : ℕ) (s : S) :
    avg step (fun x=>g x-h x) n s=avg step g n s-avg step h n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [avg,next,ih]; ring

theorem avg_mul (step : S→Bool→S) (c : ℝ) (g : S→ℝ) (n : ℕ) (s : S) :
    avg step (fun x=>c*g x) n s=c*avg step g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [avg,next,ih]; ring

theorem avg_nonneg_on (step : S→Bool→S) (I : S→Prop) (hI : ∀ s,I s→∀ b,I (step s b))
    (g : S→ℝ) (hg : ∀ s,I s→0≤g s) (n : ℕ) (s : S) (hs : I s) : 0≤avg step g n s := by
  induction n generalizing s with
  | zero => exact hg s hs
  | succ n ih =>
    simp only [avg,next]
    exact div_nonneg (add_nonneg (ih _ (hI s hs false)) (ih _ (hI s hs true))) (by norm_num)

theorem avg_mono_on (step : S→Bool→S) (I : S→Prop) (hI : ∀ s,I s→∀ b,I (step s b))
    (g h : S→ℝ) (hg : ∀ s,I s→g s≤h s) (n : ℕ) (s : S) (hs : I s) :
    avg step g n s≤avg step h n s := by
  induction n generalizing s with
  | zero => exact hg s hs
  | succ n ih =>
    simp only [avg,next]
    exact div_le_div_of_nonneg_right (add_le_add (ih _ (hI s hs false)) (ih _ (hI s hs true))) (by norm_num)

theorem avg_congr_on (step : S→Bool→S) (I : S→Prop) (hI : ∀ s,I s→∀ b,I (step s b))
    (g h : S→ℝ) (hg : ∀ s,I s→g s=h s) (n : ℕ) (s : S) (hs : I s) :
    avg step g n s=avg step h n s := by
  exact le_antisymm (avg_mono_on step I hI g h (fun x hx=>(hg x hx).le) n s hs)
    (avg_mono_on step I hI h g (fun x hx=>(hg x hx).ge) n s hs)

-- A bounded nonnegative potential with unit drift before absorption certifies the exact mean.
-- No irreducibility, positive escape probability bound, or uniqueness-of-solutions premise.
theorem bellman_mean (step : S→Bool→S) (hit I : S→Prop)
    (hI : ∀ s,I s→∀ b,I (step s b)) (habs : ∀ s,hit s→∀ b,step s b=s)
    (h : S→ℝ) (H : ℝ) (hpos : ∀ s,I s→0≤h s) (hbound : ∀ s,I s→h s≤H)
    (hzero : ∀ s,I s→hit s→h s=0)
    (hbell : ∀ s,I s→¬hit s→h s=1+next step h s)
    (s : S) (hs : I s) : HasSum (fun n=>avg step (live hit) n s) (h s) := by
  have front (x : S) (hx : I x) : next step h x=h x-live hit x := by
    by_cases ht : hit x
    · simp [next,live,ht,habs x ht false,habs x ht true]
      <;> ring
    · simp [live,ht]; linarith [hbell x hx ht]
  have recurrence (n : ℕ) : avg step h (n+1) s=avg step h n s-avg step (live hit) n s := by
    rw [avg_succ_after,avg_congr_on step I hI _ _ front n s hs,avg_sub]
  have tel (n : ℕ) : (∑ i∈range n,avg step (live hit) i s)+avg step h n s=h s := by
    induction n with
    | zero => simp [avg]
    | succ n ih => rw [sum_range_succ,recurrence]; linarith
  have hnon (n : ℕ) : 0≤avg step (live hit) n s :=
    avg_nonneg_on step I hI _ (fun x _=>by unfold live; split <;> norm_num) n s hs
  have hH (n : ℕ) : 0≤avg step h n s := avg_nonneg_on step I hI h hpos n s hs
  have summ : Summable (fun n=>avg step (live hit) n s) :=
    summable_of_sum_range_le hnon (fun n=>by linarith [tel n,hH n])
  have hd (x : S) (hx : I x) : h x≤H*live hit x := by
    by_cases ht : hit x
    · simp [live,ht,hzero x hx ht]
    · simpa [live,ht] using hbound x hx
  have hdom (n : ℕ) : avg step h n s≤H*avg step (live hit) n s := by
    rw [←avg_mul]; exact avg_mono_on step I hI _ _ hd n s hs
  have hs0 : Tendsto (fun n=>avg step (live hit) n s) atTop (𝓝 0) := summ.tendsto_atTop_zero
  have hlim0 : Tendsto (fun n=>H*avg step (live hit) n s) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=H)).mul hs0
  have hlim : Tendsto (fun n=>avg step h n s) atTop (𝓝 0) := squeeze_zero hH hdom hlim0
  have hsummed := summ.hasSum.tendsto_sum_nat.add hlim
  have eq : (fun n => (∑ i∈range n,avg step (live hit) i s)+avg step h n s) = fun _ : ℕ=>h s := funext tel
  rw [eq,add_zero] at hsummed
  have he : (∑' n,avg step (live hit) n s)=h s := tendsto_nhds_unique hsummed tendsto_const_nhds
  rw [←he]; exact summ.hasSum
end PS
