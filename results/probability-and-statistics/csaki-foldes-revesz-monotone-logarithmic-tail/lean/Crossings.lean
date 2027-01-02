import Threshold
import GaussianTail
import Disjoint
import AlmostSure
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ)
lemma neg_law {Y:Ω→ℝ} (hm:Measurable Y) {v:ℕ} (hl:μ.map Y=gaussianReal 0 (v:ℝ≥0)) :
    μ.map (fun ω=> -Y ω)=gaussianReal 0 (v:ℝ≥0) := by
  change μ.map ((fun x:ℝ=> -x)∘Y)=_
  rw [←Measure.map_map measurable_neg hm,hl,gaussianReal_map_neg,neg_zero]
lemma block_disjoint : Pairwise (fun i j=>Disjoint (Finset.Ico (Blocks.n i) (Blocks.n (i+1))) (Finset.Ico (Blocks.n j) (Blocks.n (j+1)))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
  obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hk'
  rcases lt_or_gt_of_ne hij with h|h
  · have H := Blocks.n_strict.monotone (show i+1 ≤ j by omega)
    omega
  · have H := Blocks.n_strict.monotone (show j+1 ≤ i by omega)
    omega
def hit (j:ℕ) : Set Ω := {ω|2*Real.sqrt (Blocks.n (j+1):ℝ)<B X (Blocks.n j) (Blocks.n (j+1)) ω}
lemma hit_indep (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ) : iIndepSet (hit X) μ := by
  exact sum_event X hm hi _ block_disjoint (fun j=>Ioi (2*Real.sqrt (Blocks.n (j+1):ℝ))) (fun _=>measurableSet_Ioi)
lemma hit_meas (hm:∀ i,Measurable (X i)) (j:ℕ) : MeasurableSet (hit X j) :=
  measurableSet_lt measurable_const (B_meas X hm _ _)
lemma hit_lower (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᶠ j:ℕ in atTop,Q 4≤μ.real (hit X j) := by
  have H := Blocks.n_ratio.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [H] with j hj
  have Hn : Blocks.n j<Blocks.n (j+1) := Blocks.n_strict (Nat.lt_succ_self j)
  have Hv : 0<Blocks.n (j+1)-Blocks.n j := Nat.sub_pos_of_lt Hn
  have hp : 0<(Blocks.n (j+1):ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt Hn)
  have Hc := (div_lt_iff₀ hp).mp hj
  have Hd : (Blocks.n (j+1):ℝ)≤ 2*((Blocks.n (j+1)-Blocks.n j:ℕ):ℝ) := by
    rw [Nat.cast_sub Hn.le]
    linarith
  have hp' : 0<Real.sqrt ((Blocks.n (j+1)-Blocks.n j:ℕ):ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Hv)
  unfold hit
  rw [tail_law (B_meas X hm _ _) Hv (B_law X hm hi hl _ _)]
  apply Q_anti
  rw [div_le_iff₀ hp']
  have q1 := Real.sq_sqrt hp.le
  have q2 := Real.sq_sqrt (show 0≤((Blocks.n (j+1)-Blocks.n j:ℕ):ℝ) by positivity)
  by_contra! h
  have K := mul_self_lt_mul_self (show 0≤4*Real.sqrt ((Blocks.n (j+1)-Blocks.n j:ℕ):ℝ) by positivity) h
  nlinarith
def badBack (j:ℕ) : Set Ω := {ω| Real.sqrt (Blocks.n (j+1):ℝ)/2 < -S X (Blocks.n j) ω}
lemma badBack_bound (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᶠ j:ℕ in atTop, μ.real (badBack X j)≤8*((Blocks.n j:ℝ)/Blocks.n (j+1)) := by
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hjp := Blocks.n_pos hj
  have hnp : 0<(Blocks.n j:ℝ) := by exact_mod_cast hjp
  have hnp' : 0<(Blocks.n (j+1):ℝ) := by exact_mod_cast Blocks.n_pos (Nat.succ_pos j)
  unfold badBack
  have H:=upper_gauss (measurable_neg.comp (S_meas X hm _)) hjp (neg_law (S_meas X hm _) (S_law X hm hi hl _))
    (show 0≤Real.sqrt (Blocks.n (j+1):ℝ)/2 by positivity)
  refine H.trans ?_
  have E : -(Real.sqrt (Blocks.n (j+1):ℝ)/2)^2/(2*(Blocks.n j:ℝ))= -((Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ))) := by
    rw [div_pow,Real.sq_sqrt hnp'.le]; ring
  rw [E,Real.exp_neg]
  have q : 0<(Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ)) := by positivity
  have J : (Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ)) ≤ Real.exp ((Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ))) := by
    have := Real.add_one_le_exp ((Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ))); linarith
  calc (Real.exp ((Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ))))⁻¹
        ≤ ((Blocks.n (j+1):ℝ)/(8*(Blocks.n j:ℝ)))⁻¹ := (inv_le_inv₀ (Real.exp_pos _) q).mpr J
    _ = _ := by rw [inv_div]; ring
lemma ae_cross (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
    (hl:∀ i,μ.map (X i)=gaussianReal 0 1) :
    ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, Blocks.a k<S X k ω := by
  have A := ae_hit (hit X) (hit_meas X hm) (hit_indep X hm hi) (Q 4) (Q_pos _) (hit_lower X hm hi hl)
  have B' := ae_avoid (badBack X) _ (Blocks.n_ratio.mul_left 8) (badBack_bound X hm hi hl)
  filter_upwards [A,B'] with ω ho hb
  have H : ∃ᶠ j in atTop, Blocks.a (Blocks.n (j+1)) < S X (Blocks.n (j+1)) ω := by
    apply (ho.and_eventually hb).mono
    intro j h
    have H1 : 2*Real.sqrt (Blocks.n (j+1):ℝ)<B X (Blocks.n j) (Blocks.n (j+1)) ω := h.1
    have H2 : -S X (Blocks.n j) ω≤Real.sqrt (Blocks.n (j+1):ℝ)/2 := le_of_not_gt h.2
    have H3 := S_add_B X (Blocks.n j) (Blocks.n (j+1)) (Blocks.n_strict.monotone (Nat.le_succ j)) ω
    have H4 := Blocks.a_endpoint j
    have P : 0<Real.sqrt (Blocks.n (j+1):ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Blocks.n_pos (Nat.succ_pos j))
    linarith
  rw [frequently_atTop] at H ⊢
  intro k
  obtain ⟨j,hj,hj'⟩ := H k
  exact ⟨Blocks.n (j+1),hj.trans ((Nat.le_succ _).trans (Blocks.n_strict.id_le _)),hj'⟩
end CFR
