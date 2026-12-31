import Occupation
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Filter Topology
open scoped ENNReal BigOperators
namespace Branching

/- Tannery's theorem, as proved by David Loeffler in
Mathlib.Analysis.Normed.Group.Tannery (2024, Apache-2.0).
That module is not compiled in the pilot cache; its short proof is
rechecked here from the already compiled imports. -/
lemma tannery {α β G : Type*} {𝓕 : Filter α}
    [NormedAddCommGroup G] [CompleteSpace G]
    {f : α → β → G} {g : β → G} {bound : β → ℝ} (h_sum : Summable bound)
    (hab : ∀ k : β, Tendsto (f · k) 𝓕 (𝓝 (g k)))
    (h_bound : ∀ᶠ n in 𝓕, ∀ k, ‖f n k‖ ≤ bound k) :
    Tendsto (∑' k, f · k) 𝓕 (𝓝 (∑' k, g k)) := by
  rcases isEmpty_or_nonempty β
  · simpa only [tsum_empty] using tendsto_const_nhds
  rcases 𝓕.eq_or_neBot with rfl | _
  · simp only [tendsto_bot]
  have h_g_le (k : β) : ‖g k‖ ≤ bound k :=
    le_of_tendsto (tendsto_norm.comp (hab k)) <| h_bound.mono (fun n h => h k)
  have h_sumg : Summable (‖g ·‖) :=
    h_sum.of_norm_bounded (fun k ↦ (norm_norm (g k)).symm ▸ h_g_le k)
  have h_suma : ∀ᶠ n in 𝓕, Summable (‖f n ·‖) := by
    filter_upwards [h_bound] with n h
    exact h_sum.of_norm_bounded <| by simpa only [norm_norm] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ⟨S, hS⟩ := h_sum
  obtain ⟨T, hT⟩ : ∃ (T : Finset β), dist (∑ b ∈ T, bound b) S < ε / 3 := by
    rw [HasSum, Metric.tendsto_nhds] at hS
    exact Eventually.exists <| hS _ (by positivity)
  have h1 : ∑' (k : (Tᶜ : Set β)), bound k < ε / 3 := by
    calc _ ≤ ‖∑' (k : (Tᶜ : Set β)), bound k‖ := Real.le_norm_self _
         _ = ‖S - ∑ b ∈ T, bound b‖ := congrArg _ ?_
         _ < ε / 3 := by rwa [dist_eq_norm, norm_sub_rev] at hT
    simpa only [h_sum.sum_add_tsum_compl, eq_sub_iff_add_eq'] using hS.tsum_eq
  have h2 : Tendsto (∑ k ∈ T, f · k) 𝓕 (𝓝 (T.sum g)) := tendsto_finsetSum _ (fun i _ ↦ hab i)
  rw [Metric.tendsto_nhds] at h2
  filter_upwards [h2 (ε / 3) (by positivity), h_suma, h_bound] with n hn h_suma h_bound
  rw [dist_eq_norm, ← h_suma.of_norm.tsum_sub h_sumg.of_norm,
    ← (h_suma.of_norm.sub h_sumg.of_norm).sum_add_tsum_compl (s := T),
    (by ring : ε = ε / 3 + (ε / 3 + ε / 3))]
  refine (norm_add_le _ _).trans_lt (add_lt_add ?_ ?_)
  · simpa only [dist_eq_norm, Finset.sum_sub_distrib] using hn
  · rw [(h_suma.subtype _).of_norm.tsum_sub (h_sumg.subtype _).of_norm]
    refine (norm_sub_le _ _).trans_lt (add_lt_add ?_ ?_)
    · refine ((norm_tsum_le_tsum_norm (h_suma.subtype _)).trans ?_).trans_lt h1
      exact (h_suma.subtype _).tsum_le_tsum (h_bound ·) (h_sum.subtype _)
    · refine ((norm_tsum_le_tsum_norm (h_sumg.subtype _)).trans ?_).trans_lt h1
      exact (h_sumg.subtype _).tsum_le_tsum (h_g_le ·) (h_sum.subtype _)

lemma p_le_one (A:Offspring) (n:ℕ):A.p n≤1:=by
  rw [←A.total]; exact ENNReal.le_tsum n
lemma p_ne_top (A:Offspring) (n:ℕ):A.p n≠⊤:=ne_top_of_le_ne_top (by simp) (p_le_one A n)

def w (A:Offspring) (n:ℕ):ℝ:=(A.p n).toReal
def realExpect (A:Offspring) (f:ℕ→ℝ):ℝ:=∑' n,w A n*f n

lemma w_nonneg (A:Offspring) (n:ℕ):0≤w A n:=ENNReal.toReal_nonneg
lemma w_sum (A:Offspring):∑' n,w A n=1:=by
  have h:=ENNReal.tsum_toReal_eq (p_ne_top A)
  rw [A.total,ENNReal.toReal_one] at h
  exact h.symm

lemma w_summable (A:Offspring):Summable (w A):=
  ENNReal.summable_toReal (by rw [A.total]; simp)

lemma w_nat_summable (A:Offspring):Summable (fun n=>w A n*(n:ℝ)):=by
  have h:=ENNReal.summable_toReal A.finite_mean
  simpa [w,ENNReal.toReal_mul] using h

lemma w_nat_mean (A:Offspring):∑' n,w A n*(n:ℝ)=mean A:=by
  have h:(∑' n,A.p n*(n:E)).toReal=∑' n,(A.p n*(n:E)).toReal:=
    ENNReal.tsum_toReal_eq (fun n=>ENNReal.mul_ne_top (p_ne_top A n) (by simp))
  simpa [mean,meanE,w,ENNReal.toReal_mul] using h.symm

def Y (A:Offspring) (n:ℕ):ℝ:=(n:ℝ)-mean A
def V (A:Offspring) (n:ℕ):ℝ:=|Y A n|

lemma Y_summable (A:Offspring):Summable (fun n=>w A n*Y A n):=by
  have h:Summable (fun n=>w A n*(n:ℝ)-w A n*mean A):=
    (w_nat_summable A).sub ((w_summable A).mul_right _)
  simpa [Y,mul_sub] using h

lemma Y_centered (A:Offspring):realExpect A (Y A)=0:=by
  unfold realExpect Y
  simp_rw [mul_sub]
  rw [(w_nat_summable A).tsum_sub ((w_summable A).mul_right _),tsum_mul_right,
    w_sum,w_nat_mean,one_mul,sub_self]

lemma mean_pos (A:Offspring):0<mean A:=lt_trans zero_lt_one A.supercritical

def absMoment (A:Offspring):E:=∑' n,A.p n*ENNReal.ofReal (V A n)

lemma absMoment_finite (A:Offspring):absMoment A≠⊤:=by
  have hV:∀ n:ℕ,V A n≤(n:ℝ)+mean A:=by
    intro n
    unfold V Y
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n,(mean_pos A).le]
  have h:absMoment A≤meanE A+ENNReal.ofReal (mean A):=by
    unfold absMoment meanE
    have hle:∀ n:ℕ,A.p n*ENNReal.ofReal (V A n)≤A.p n*((n:E)+ENNReal.ofReal (mean A)):=by
      intro n
      have h':ENNReal.ofReal (V A n)≤ENNReal.ofReal ((n:ℝ)+mean A):=ENNReal.ofReal_le_ofReal (hV n)
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (mean_pos A).le] at h'
      simp only [ENNReal.ofReal_natCast] at h'
      exact mul_le_mul' le_rfl h'
    refine (ENNReal.tsum_le_tsum hle).trans_eq ?_
    simp_rw [mul_add]
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,A.total,one_mul]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨A.finite_mean,ENNReal.ofReal_ne_top⟩) h

lemma absMoment_summable (A:Offspring):Summable (fun n=>w A n*V A n):=by
  have h:=ENNReal.summable_toReal (absMoment_finite A)
  simpa [w,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),V] using h

def cutY (A:Offspring) (r:ℝ) (j n:ℕ):ℝ:=by
  classical exact if V A n≤r^j then Y A n else 0

def muCut (A:Offspring) (r:ℝ) (j:ℕ):ℝ:=realExpect A (cutY A r j)

lemma cut_abs_le (A:Offspring) {r:ℝ} (hr:1<r) (j n:ℕ):
    |cutY A r j n|≤r^j:=by
  classical unfold cutY
  split
  · rename_i h; exact h
  · simp [pow_nonneg (lt_trans zero_lt_one hr).le]

lemma cut_tendsto (A:Offspring) {r:ℝ} (hr:1<r):
    Tendsto (muCut A r) atTop (𝓝 0):=by
  classical
  have ht:∀ n:ℕ,Tendsto (fun j=>w A n*cutY A r j n) atTop (𝓝 (w A n*Y A n)):=by
    intro n
    have he:∀ᶠ j:ℕ in atTop,V A n≤r^j:=
      (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (V A n)
    have hc:Tendsto (fun _ : ℕ=>w A n*Y A n) atTop (𝓝 (w A n*Y A n)):=tendsto_const_nhds
    apply hc.congr'
    filter_upwards [he] with j hj
    simp [cutY,hj]
  have hb:∀ j n:ℕ,‖w A n*cutY A r j n‖≤w A n*V A n:=by
    intro j n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nonneg A n)]
    apply mul_le_mul_of_nonneg_left _ (w_nonneg A n)
    unfold cutY V
    split <;> simp
  have hg:=tannery (absMoment_summable A) ht (Eventually.of_forall hb)
  change Tendsto (muCut A r) atTop (𝓝 (realExpect A (Y A))) at hg
  rwa [Y_centered] at hg

lemma cut_mean_small (A:Offspring) {r ε:ℝ} (hr:1<r) (hε:0<ε):
    ∃ J:ℕ,∀ j≥J,|muCut A r j|≤ε/2:=by
  have ht:= cut_tendsto A hr
  rw [Metric.tendsto_nhds] at ht
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (ht (ε/2) (by positivity))
  refine ⟨J,fun j hj=>?_⟩
  have hh:=hJ j hj
  rw [Real.dist_eq,sub_zero] at hh
  exact hh.le

#print axioms absMoment_finite
#print axioms Y_centered
#print axioms cut_mean_small
end Branching
