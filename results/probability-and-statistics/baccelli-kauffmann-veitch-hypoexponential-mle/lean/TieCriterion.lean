import TwoLocal
import Consistency
import Tangent
import Fisher
import Curvature
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
def mean2 (d : ℕ→ℝ) (n : ℕ) : ℝ := mean (fun i => (d i)^2) n
def localAvg (d : ℕ→ℝ) (n : ℕ) (q : ℝ×ℝ) : ℝ :=
  (∑ i∈Finset.range n,localLog q.1 q.2 (d i))/n
def avgD1 (d : ℕ→ℝ) (n : ℕ) (q : ℝ×ℝ) (v w : ℝ) : ℝ :=
  (∑ i∈Finset.range n,D1 q.1 q.2 (d i) v w)/n
def avgD2 (d : ℕ→ℝ) (n : ℕ) (q : ℝ×ℝ) (v w : ℝ) : ℝ :=
  (∑ i∈Finset.range n,D2 q.1 q.2 (d i) v w)/n
lemma avg_line_D1 (d : ℕ→ℝ) (n : ℕ) (r h v w t : ℝ)
    (hq : 0<Q (r+t*v) (h+t*w)) (hh : 0≤h+t*w) :
    HasDerivAt (fun s => localAvg d n (r+s*v,h+s*w)) (avgD1 d n (r+t*v,h+t*w) v w) t := by
  exact (HasDerivAt.fun_sum (fun i (_ : i∈Finset.range n) => local_D1 r h (d i) v w t hq hh)).div_const _
lemma avg_line_D2 (d : ℕ→ℝ) (n : ℕ) (r h v w t : ℝ)
    (hq : 0<Q (r+t*v) (h+t*w)) (hh : 0≤h+t*w) :
    HasDerivAt (fun s => avgD1 d n (r+s*v,h+s*w) v w) (avgD2 d n (r+t*v,h+t*w) v w) t := by
  exact (HasDerivAt.fun_sum (fun i (_ : i∈Finset.range n) => local_D2 r h (d i) v w t hq hh)).div_const _
def diag (d : ℕ→ℝ) (n : ℕ) : ℝ := 2/mean d n
lemma diag_pos (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i) : 0<diag d n :=
  div_pos (by norm_num) (mean_pos d hn hd)
lemma diag_value (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) {r : ℝ} (hr : 0<r) :
    localAvg d n (r,0)=2*Real.log r+mean (fun i=>Real.log (d i)) n-r*mean d n := by
  unfold localAvg mean localLog Q
  simp only [sub_zero,zero_mul,A_initial.1,Real.log_one,add_zero,Real.log_pow]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp
  field_simp [Nat.cast_ne_zero.mpr hn.ne'] <;> ring
lemma diag_max_strict (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i) {r : ℝ}
    (hr : 0<r) (hne : r≠diag d n) :
    localAvg d n (r,0)<localAvg d n (diag d n,0) := by
  have hD := diag_pos d hn hd
  have H := Real.log_lt_sub_one_of_pos (div_pos hr hD) (fun h => hne ((div_eq_one_iff_eq hD.ne').mp h))
  rw [Real.log_div hr.ne' hD.ne'] at H
  rw [diag_value d hn hr,diag_value d hn hD]
  unfold diag at *
  have hm := mean_pos d hn hd
  have E : r/(2/mean d n)=r*mean d n/2 := by field_simp [hm.ne'] <;> ring
  rw [E] at H
  have E' : (2/mean d n)*mean d n=2 := div_mul_cancel₀ _ hm.ne'
  rw [E']
  linarith
lemma diag_D1 (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i) (v w : ℝ) :
    avgD1 d n (diag d n,0) v w=(mean2 d n/6-(mean d n)^2/4)*w := by
  have hm := mean_pos d hn hd
  have hD := diag_pos d hn hd
  unfold avgD1
  simp_rw [score_at_truth hD,scoreR,scoreH,Finset.sum_add_distrib,←Finset.mul_sum]
  -- expand each of the two centered score sums; denominators are nonzero.
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.sum_div]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold diag mean2 mean
  field_simp [Nat.cast_ne_zero.mpr hn.ne', show (∑ i∈Finset.range n,d i)≠0 by
    exact (Finset.sum_pos (fun i _ => hd i) ⟨0,Finset.mem_range.mpr hn⟩).ne'] <;> ring
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
lemma localAvg_eq (hμ : UnitExpLaw μ) (d : ℕ→ℝ) (hd : ∀ i,0<d i) (n : ℕ)
    {q : ℝ×ℝ} (hq : q∈localDomain) :
    localAvg d n q=avgLog μ d n (fromLocal q) := by
  rcases q with ⟨r,h⟩
  unfold localAvg avgLog
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (two_log_eq μ hμ hq (hd i)).symm)
lemma global_to_local (hμ : UnitExpLaw μ) (d : ℕ→ℝ) (hd : ∀ i,0<d i) {n : ℕ}
    {p : Param 1} (hp : globalMax μ d n p) :
    IsMaxOn (localAvg d n) localDomain (toLocal p) := by
  intro q hq
  change localAvg d n q≤localAvg d n (toLocal p)
  rw [localAvg_eq μ hμ d hd n hq,localAvg_eq μ hμ d hd n (toLocal_valid hp.1),local_inverse hp.1]
  exact hp.2 (fromLocal_finite hq)
/-- Exact tie criterion from strict concavity along the segment from the
    restricted maximizer to the global one. It includes equality. -/
theorem tie_criterion (hμ : UnitExpLaw μ) (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (hd : ∀ i,0<d i)
    {p : Param 1} (hp : globalMax μ d n p)
    (hstrict : (toLocal p).2>0 →
      StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t =>
        localAvg d n (diag d n+t*((toLocal p).1-diag d n), t*(toLocal p).2))) :
    (toLocal p).2=0 ↔ mean2 d n≤3/2*(mean d n)^2 := by
  let q := toLocal p
  let r := diag d n
  have hr := diag_pos d hn hd
  have hq := toLocal_valid hp.1
  have hmax := global_to_local μ hμ d hd hp
  have hD : (r,0)∈localDomain := ⟨hr,le_rfl,by positivity⟩
  have hnn : 0≤q.2 := hq.2.1
  apply tie_boundary_iff (mean d n) (mean2 d n) q.2 hnn
  · intro hh
    have H := avg_line_D1 d n r 0 (q.1-r) q.2 0 (by unfold Q; simpa using sq_pos_of_pos hr) (by simp)
    simp only [zero_mul,add_zero,zero_add] at H
    rw [diag_D1 d hn hd] at H
    have H' : HasDerivWithinAt (fun t : ℝ=>localAvg d n (r+t*(q.1-r),t*q.2))
        ((mean2 d n/6-(mean d n)^2/4)*q.2) (Ioi 0) 0 := by
      simpa only [zero_add] using H.hasDerivWithinAt
    apply inward_positive (hstrict hh) H'
    simpa [r,q] using hmax hD
  · intro hh
    have he : q.1=r := by
      by_contra hn'
      have H := diag_max_strict d hn hd hq.1 hn'
      have HE : q=(q.1,0) := Prod.ext rfl hh
      have hhmax := hmax hD
      change localAvg d n (r,0)≤localAvg d n q at hhmax
      rw [HE] at hhmax
      exact (not_lt_of_ge hhmax) H
    have hqD : q=(r,0) := Prod.ext he hh
    let f : ℝ→ℝ := fun t => localAvg d n (r,t)
    have H := avg_line_D1 d n r 0 0 1 0 (by unfold Q; simpa using sq_pos_of_pos hr) (by simp)
    simp only [zero_mul,add_zero,zero_add] at H
    rw [diag_D1 d hn hd] at H
    have hd' : HasDerivWithinAt f (mean2 d n/6-(mean d n)^2/4) (Ioi 0) 0 := by
      simpa [f] using H.hasDerivWithinAt
    apply boundary_nonpos hd'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sq_pos_of_pos hr))] with t ht ht'
    have H := hmax (show (r,t)∈localDomain from ⟨hr,ht.le,ht'⟩)
    change localAvg d n (r,t) ≤ localAvg d n q at H
    rw [hqD] at H
    exact H
end
end BKV
