import Model
import Defect
import Rational
import AltLim
import Shift
noncomputable section
open Filter Set Topology
namespace CSS

theorem affine_cofinal (t : ℕ) : Tendsto (fun n : ℕ => t+2*n) atTop atTop :=
  tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k,fun n hn => by omega⟩

theorem affine_cofinal_odd (t : ℕ) : Tendsto (fun n : ℕ => t+2*n+1) atTop atTop :=
  tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k,fun n hn => by omega⟩

theorem zero_limit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : ¬ Exceptional x) :
    Tendsto (fun m => f m x) atTop (𝓝 0) := by
  by_cases h1 : x=1
  · simpa [h1] using f_endpoint_one
  have hx1 : x<1 := lt_of_le_of_ne hx.2 h1
  have he : ¬ ∃ t, ∀ n≥t, digit x (n+1) ≠ digit x n := by
    intro hh
    exact h (alt_to_exceptional hx.1 hh)
  have hc := defect_first (digit x) he
  have hD : Tendsto fibnorm atTop (𝓝 (phi^2 / Real.sqrt 5)) := fib_limit
  have H := hc.div hD fib_lim_pos.ne'
  rw [zero_div] at H
  exact H.congr' (Eventually.of_forall fun n => (f_ratio hx.1 hx1 n).symm)

theorem ratio_ne {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a=phi*b ∨ b=phi*a) : a ≠ b := by
  intro e
  have H : b < phi*b := by linarith [mul_lt_mul_of_pos_right phi_one hb]
  rcases h with hh|hh <;> rw [e] at hh <;> linarith

theorem positive_two_cycle {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (h : Exceptional x) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ (a=phi*b ∨ b=phi*a) ∧ a≠b ∧
      Tendsto (fun n : ℕ => f (2*n) x) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => f (2*n+1) x) atTop (𝓝 b) := by
  have hx1 : x<1 := lt_of_le_of_ne hx.2 (by intro e; exact exceptional_not_one (e ▸ h))
  obtain ⟨t,ht⟩ := exceptional_to_alt hx.1 h
  obtain ⟨A,B,hA,hB,hR,ha,hb⟩ := alt_limit (digit x) ht
  let c := phi^2 / Real.sqrt 5
  have hc : 0<c := fib_lim_pos
  have hd : Tendsto fibnorm atTop (𝓝 c) := fib_limit
  have ha' : Tendsto (fun n : ℕ => f (t+2*n) x) atTop (𝓝 (A/c)) := by
    refine (ha.div (hd.comp (affine_cofinal t)) hc.ne').congr' ?_
    exact Eventually.of_forall fun n => (f_ratio hx.1 hx1 _).symm
  have hb' : Tendsto (fun n : ℕ => f (t+2*n+1) x) atTop (𝓝 (B/c)) := by
    refine (hb.div (hd.comp (affine_cofinal_odd t)) hc.ne').congr' ?_
    exact Eventually.of_forall fun n => (f_ratio hx.1 hx1 _).symm
  have hA' := div_pos hA hc
  have hB' := div_pos hB hc
  have hR' : A/c = phi*(B/c) ∨ B/c = phi*(A/c) := by
    rcases hR with hR|hR
    · left; rw [hR]; ring
    · right; rw [hR]; ring
  have hn := ratio_ne hA' hB' hR'
  rcases parity_shift (fun n => f n x) ha' hb' with ⟨hae,hbo⟩|⟨hbe,hao⟩
  · exact ⟨A/c,B/c,hA',hB',hR',hn,hae,hbo⟩
  · exact ⟨B/c,A/c,hB',hA',hR'.symm,Ne.symm hn,hbe,hao⟩

theorem exceptional_no_limit {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (h : Exceptional x) :
    ¬ ∃ a : ℝ, Tendsto (fun m => f m x) atTop (𝓝 a) := by
  obtain ⟨a,b,_,_,_,hn,ha,hb⟩ := positive_two_cycle hx h
  exact no_full_limit (t:=0) (fun n => f n x) (by simpa using ha) (by simpa using hb) hn

theorem converges_iff {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (∃ c : ℝ, Tendsto (fun m => f m x) atTop (𝓝 c)) ↔ ¬ Exceptional x := by
  constructor
  · intro h he
    exact exceptional_no_limit hx he h
  · intro h
    exact ⟨0, zero_limit hx h⟩

/-- Full pointwise classification of both parity limits and the full sequence. -/
theorem pointwise_classification {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∃ a b : ℝ,
      Tendsto (fun n : ℕ => f (2*n) x) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => f (2*n+1) x) atTop (𝓝 b) ∧
      ((a=0 ∧ b=0) ↔ ¬ Exceptional x) ∧
      ((0<a ∧ 0<b ∧ a≠b ∧ (a=phi*b ∨ b=phi*a)) ↔ Exceptional x)) ∧
    ((∃ c : ℝ, Tendsto (fun m => f m x) atTop (𝓝 c)) ↔ ¬ Exceptional x) := by
  refine ⟨?_,converges_iff hx⟩
  by_cases h : Exceptional x
  · obtain ⟨a,b,ha,hb,hr,hn,hea,heb⟩ := positive_two_cycle hx h
    refine ⟨a,b,hea,heb,?_,?_⟩
    · simp [h,ha.ne',hb.ne']
    · simp [ha,hb,hn,hr,h]
  · have H := zero_limit hx h
    refine ⟨0,0,?_,?_,by simp [h],by simp [h]⟩
    · simpa only [zero_add,Function.comp_def] using H.comp (affine_cofinal 0)
    · simpa only [zero_add,Function.comp_def] using H.comp (affine_cofinal_odd 0)

theorem exceptional_third : Exceptional (1/3:ℝ) := ⟨0,1,by norm_num,by norm_num⟩

theorem third_no_limit : ¬∃ c : ℝ, Tendsto (fun m => f m (1/3)) atTop (𝓝 c) :=
  exceptional_no_limit (by constructor <;> norm_num) exceptional_third

/-- Literal Conjecture 1.53, including its nonzero-limit predicate as printed. -/
def OriginalConjecture : Prop :=
  ∀ x∈Icc (0:ℝ) 1, ∃ c : ℝ, Tendsto (fun m => f m x) atTop (𝓝 c) ∧
    (c≠0 ↔ ∃ (a t : ℕ), 1≤a ∧ x=(a:ℝ)/(3*(2:ℝ)^t))

theorem original_false : ¬ OriginalConjecture := by
  intro h
  obtain ⟨c,hc,_⟩ := h (1/3) (by constructor <;> norm_num)
  exact third_no_limit ⟨c,hc⟩

/-- Even the printed exceptional-set prediction fails at the dyadic endpoint. -/
theorem printed_nonzero_false_at_one :
    (∃ a t : ℕ, 1≤a ∧ (1:ℝ)=(a:ℝ)/(3*(2:ℝ)^t)) ∧
    Tendsto (fun m => f m 1) atTop (𝓝 0) :=
  ⟨⟨3,0,by norm_num,by norm_num⟩,f_endpoint_one⟩

end CSS
