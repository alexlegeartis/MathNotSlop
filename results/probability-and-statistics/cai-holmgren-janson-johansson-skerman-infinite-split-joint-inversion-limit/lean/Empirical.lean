import Mathlib.Tactic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace SplitLimit

def count (J:ℕ→ℕ) (m i:ℕ):ℕ:=((range m).filter (fun j=>J j=i)).card
def occupied (J:ℕ→ℕ) (m:ℕ):Finset ℕ:=(range m).image J
def emp (J:ℕ→ℕ) (m i:ℕ):ℝ:=(count J m i:ℝ)/(m:ℝ)
def entTerm (p:ℝ):ℝ:= -(p*Real.log p)
def entropy (v:ℕ→ℝ):ℝ:=∑' i,entTerm (v i)
def empEntropy (J:ℕ→ℕ) (m:ℕ):ℝ:=∑ i∈occupied J m,entTerm (emp J m i)
def loss (x:ℝ):ℝ:= -Real.log x
def average (J:ℕ→ℕ) (m:ℕ) (f:ℝ→ℝ) (v:ℕ→ℝ):ℝ:= (∑ j∈range m,f (v (J j)))/(m:ℝ)
@[simp] lemma ent_zero:entTerm 0=0:=by simp [entTerm]
lemma ent_nonneg {p:ℝ} (h0:0≤p) (h1:p≤1):0≤entTerm p:=by
  unfold entTerm; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))
lemma ent_cont:Continuous entTerm:=Real.continuous_mul_log.neg
lemma count_le (J:ℕ→ℕ) (m i:ℕ):count J m i≤m:=by unfold count; exact (card_filter_le _ _).trans_eq (card_range _)
lemma count_pos_iff (J:ℕ→ℕ) (m i:ℕ):0<count J m i↔i∈occupied J m:=by
  unfold count occupied; rw [card_pos]; constructor
  · rintro ⟨j,hj⟩; exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  · intro hi; obtain ⟨j,hj,he⟩:=mem_image.mp hi; exact ⟨j,mem_filter.mpr ⟨hj,he⟩⟩
lemma count_sum (J:ℕ→ℕ) (m:ℕ):∑ i∈occupied J m,count J m i=m:=by
  simpa [occupied,count] using (card_eq_sum_card_image J (range m)).symm
lemma emp_nonneg (J:ℕ→ℕ) (m i:ℕ):0≤emp J m i:=by unfold emp; positivity
lemma emp_le_one (J:ℕ→ℕ) (m i:ℕ):emp J m i≤1:=by
  by_cases hm:m=0
  · simp [emp,hm]
  unfold emp; exact (div_le_one (by positivity : 0<(m:ℝ))).mpr (by exact_mod_cast count_le J m i)
lemma emp_pos {J:ℕ→ℕ} {m i:ℕ} (hm:0<m) (hi:i∈occupied J m):0<emp J m i:=by
  unfold emp; exact div_pos (by exact_mod_cast (count_pos_iff J m i).mpr hi) (by positivity)
lemma emp_zero {J:ℕ→ℕ} {m i:ℕ} (hi:i∉occupied J m):emp J m i=0:=by
  have h:count J m i=0:=by by_contra hb; exact hi ((count_pos_iff J m i).mp (Nat.pos_of_ne_zero hb))
  simp [emp,h]
lemma emp_sum {J:ℕ→ℕ} {m:ℕ} (hm:0<m):∑ i∈occupied J m,emp J m i=1:=by
  unfold emp; rw [←sum_div,←Nat.cast_sum,count_sum,div_self (by positivity)]
lemma summable_emp (J:ℕ→ℕ) (m:ℕ):Summable (emp J m):=summable_of_ne_finset_zero (s:=occupied J m) (fun _=>emp_zero)
lemma tsum_emp {J:ℕ→ℕ} {m:ℕ} (hm:0<m):∑' i,emp J m i=1:=by
  rw [tsum_eq_sum (s:=occupied J m) (fun _=>emp_zero)]; exact emp_sum hm
lemma empEntropy_nonneg (J:ℕ→ℕ) (m:ℕ):0≤empEntropy J m:=sum_nonneg (fun _ _=>ent_nonneg (emp_nonneg ..) (emp_le_one ..))
lemma empirical_entropy_eq (J:ℕ→ℕ) (m:ℕ):entropy (emp J m)=empEntropy J m:=by
  unfold entropy empEntropy; apply tsum_eq_sum; intro i hi; rw [emp_zero hi,ent_zero]
lemma fiber_average {J:ℕ→ℕ} {m:ℕ} (f:ℝ→ℝ) (v:ℕ→ℝ):
    ∑ i∈occupied J m,emp J m i*f (v i)=average J m f v:=by
  unfold emp average
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div]
  congr 1
  have H:=sum_fiberwise_of_maps_to' (s:=range m) (t:=occupied J m) (g:=J) (fun j hj=>mem_image_of_mem J hj) (fun i=>f (v i))
  simpa [count,smul_eq_mul] using H
lemma entropy_le_cross {J:ℕ→ℕ} {m:ℕ} {v:ℕ→ℝ} (hm:0<m)
    (hv:∀ i,0≤v i) (hs:Summable v) (hv1:∑' i,v i=1)
    (hj:∀ j<m,0<v (J j)) : empEntropy J m≤average J m loss v:=by
  -- for a positive empirical coordinate p, p log(v/p) ≤ v−p
  have H (i:ℕ) (hi:i∈occupied J m):entTerm (emp J m i)-emp J m i*loss (v i)≤v i-emp J m i:=by
    obtain ⟨j,hj0,rfl⟩:=mem_image.mp hi
    have hp:=emp_pos hm hi
    have hvi:=hj j (mem_range.mp hj0)
    have hb:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hvi hp)) hp.le
    rw [Real.log_div hvi.ne' hp.ne'] at hb
    have he:emp J m (J j)*(v (J j)/emp J m (J j)-1)=v (J j)-emp J m (J j):=by field_simp [hp.ne'] <;> ring
    rw [he] at hb; unfold entTerm loss; linarith
  have hb:=sum_le_sum H
  rw [sum_sub_distrib,sum_sub_distrib,fiber_average,emp_sum hm] at hb
  have hf:∑ i∈occupied J m,v i≤1:=by rw [←hv1]; exact hs.sum_le_tsum _ (fun i _=>hv i)
  unfold empEntropy; linarith
lemma entropy_exp_le {J:ℕ→ℕ} {m:ℕ} {v:ℕ→ℝ} (hm:0<m) (hv:∀ i,0≤v i)
    (hs:Summable v) (hv1:∑' i,v i=1) (hj:∀ j<m,0<v (J j)) (t:ℝ) (ht:0≤t):
    Real.exp (t*empEntropy J m)≤average J m (fun x=>Real.exp (t*loss x)) v:=by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (entropy_le_cross hm hv hs hv1 hj) ht)).trans ?_
  have H:=convexOn_exp.map_sum_le (t:=range m) (w:=fun _=>1/(m:ℝ)) (p:=fun j=>t*loss (v (J j))) (fun _ _=>by positivity) (by simp [sum_const,nsmul_eq_mul,show (m:ℝ)≠0 by positivity]) (fun _ _=>Set.mem_univ _)
  simp only [smul_eq_mul] at H
  unfold average loss at *
  have H1:∑ j∈range m,1/(m:ℝ)*(t*(-Real.log (v (J j))))=t*((∑ j∈range m,-Real.log (v (J j)))/(m:ℝ)):=by
    rw [Finset.sum_div,Finset.mul_sum]; apply sum_congr rfl; intro j hj; ring
  have H2:∑ j∈range m,1/(m:ℝ)*Real.exp (t*(-Real.log (v (J j))))=(∑ j∈range m,Real.exp (t*(-Real.log (v (J j)))))/(m:ℝ):=by rw [Finset.sum_div]; apply sum_congr rfl; intro j hj; ring
  rwa [H1,H2] at H
end SplitLimit
