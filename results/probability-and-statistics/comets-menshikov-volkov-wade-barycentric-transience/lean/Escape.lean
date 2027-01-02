import Centered
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal Topology
namespace CMVW
noncomputable section
lemma path_weighted (ω : Ω) (n : ℕ) :
    166*(∑ i∈range n,1/((i:ℝ)+800)) + G ω 799 - 2*W (Y ω 800)^2/800 ≤
      G ω (n+799)+2*(∑ i∈range n,noise i ω) := by
  let w : ℕ→ℝ := fun i=>W (Y ω (i+800))
  let y : ℕ→ℝ := fun i=>Y ω (i+800)
  let g : ℕ→ℝ := fun i=>G ω (i+799)
  have low (i : ℕ) : 200-w i≤y i := lower_y _
  have move (i : ℕ) : g (i+1)-g i=y i/((i:ℝ)+800) := by
    have H := G_succ ω (i+799)
    have h : i+799+1=i+800 := by omega
    rw [h] at H
    change G ω (i+1+799)-G ω (i+799)=Y ω (i+800)/((i:ℝ)+800)
    rw [show i+1+799=i+800 by omega]
    push_cast at H
    norm_num [add_assoc] at H
    exact H
  have dr (i : ℕ) : (w (i+1)^2-w i^2)/((i:ℝ)+800) ≤
      noise i ω+(17-w i/2)/((i:ℝ)+800) := by
    have H := div_le_div_of_nonneg_right (qW_drift (n:=i+800) (by omega) ω)
      (show 0≤(i:ℝ)+800 by positivity)
    have a : i+1+800=i+800+1 := by omega
    simp only [w,a,noise,diffW]
    simp only [sub_div] at H ⊢
    linarith
  exact weighted_drift w y g (fun i=>noise i ω) low move dr n
lemma nat_shift_tendsto (k : ℕ) : Tendsto (fun n : ℕ=>n+k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  omega
lemma eventual_G (ω : Ω) {c : ℝ} (hc : Tendsto (fun n=>∑ i∈range n,noise i ω) atTop (𝓝 c)) :
    ∃ b : ℝ, ∀ᶠ n in atTop, 166*(∑ i∈range n,1/((i:ℝ)+800))-b ≤ G ω (n+800) := by
  have H := hc.eventually_lt_const (show c<c+1 by linarith)
  have J : ∀ᶠ n : ℕ in atTop, ∑ i∈range (n+1),noise i ω < c+1 :=
    (nat_shift_tendsto 1).eventually H
  refine ⟨2*(c+1)-G ω 799+2*W (Y ω 800)^2/800,?_⟩
  filter_upwards [J] with n hn
  have h := path_weighted ω (n+1)
  rw [sum_range_succ,show n+1+799=n+800 by omega] at h
  have p : 0≤1/((n:ℝ)+800) := by positivity
  linarith
lemma growth : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 70*log ((n:ℝ)+1)-C ≤ X ω n := by
  filter_upwards [noise_conv,W_tail] with ω h ht
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := eventual_G ω hc
  have H : ∀ᶠ n : ℕ in atTop, W (Y ω (n+800)) ≤ 96*log ((((n+800:ℕ):ℝ))+1) :=
    (nat_shift_tendsto 800).eventually ht
  have J : ∀ᶠ n : ℕ in atTop, 70*log ((n:ℝ)+801)-(b+166*log 800)≤X ω (n+800) := by
    filter_upwards [H,hb] with n hn hg
    have hy := lower_y (Y ω (n+800))
    change W (Y ω (n+800)) ≤ 96*log ((((n+800:ℕ):ℝ))+1) at hn
    push_cast at hn
    norm_num [add_assoc] at hn
    have he : X ω (n+800)=G ω (n+800)+Y ω (n+800) := by unfold G; ring
    exact final_log he (by unfold K at hy; linarith) hg
  refine ⟨b+166*log 800,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp J
  apply eventually_atTop.mpr
  refine ⟨N+800,fun k hk=>?_⟩
  have hl : N≤k-800 := by omega
  have hn := hN (k-800) hl
  have h : k-800+800=k := by omega
  have hr : ((k-800:ℕ):ℝ)+801=(k:ℝ)+1 := by
    rw [Nat.cast_sub (by omega)]
    ring
  simpa only [hr,h] using hn
lemma absolute_escape : ∀ᵐ ω ∂μ, Tendsto (fun n=>|X ω n|) atTop atTop := by
  filter_upwards [growth] with ω h
  obtain ⟨C,hC⟩ := h
  have H : Tendsto (fun n : ℕ=>70*log ((n:ℝ)+1)-C) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atTop_add_const_right atTop (-C) ((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num : (0:ℝ)<70))
  refine tendsto_atTop_mono' _ ?_ H
  filter_upwards [hC] with n hn
  exact hn.trans (le_abs_self _)
lemma counterexample : ∀ᵐ ω ∂μ, (∃ C : ℝ, ∃ᶠ n in atTop, |X ω n-G ω n|≤C) ∧
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 70*log ((n:ℝ)+1)-C≤X ω n) ∧
    Tendsto (fun n=>|X ω n|) atTop atTop := by
  filter_upwards [relative_returns,growth,absolute_escape] with ω hr hg ha
  exact ⟨by simpa only [←Y_eq] using hr,hg,ha⟩
end
end CMVW
