import Moments
open scoped BigOperators Topology Matrix
open Filter Set MeasureTheory Matrix
namespace Jackson
noncomputable section

theorem mask_cont (j : ℕ) : Continuous (mask j) := by
  have hc := (factor_smooth j 0).continuous
  have he : mask j = fun x => 1-factor j 0 x := by
    funext x; simp [factor]
  rw [he]
  exact continuous_const.sub hc

theorem moment_cont {W g : ℝ → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hs : HasCompactSupport g) (j k : ℕ) :
    Continuous (fun e => moment (weight W j e) g k) := by
  let l := fun x => 1-mask j x
  let r := mask j
  let q := fun x : ℝ => (x^2)^k*g x*W x^2
  let p₀ := fun x => q x*(l x)^2
  let p₁ := fun x => 2*q x*l x*r x
  let p₂ := fun x => q x*(r x)^2
  have hl : Continuous l := continuous_const.sub (mask_cont j)
  have hr : Continuous r := mask_cont j
  have hq : Continuous q := (((continuous_id.pow 2).pow k).mul hg).mul (hW.pow 2)
  have hq' : HasCompactSupport q := (hs.mul_left (f:=fun x : ℝ => (x^2)^k)).mul_right
  have h₀ : Integrable p₀ := (hq.mul (hl.pow 2)).integrable_of_hasCompactSupport hq'.mul_right
  have h₁ : Integrable p₁ :=
    (((continuous_const.mul hq).mul hl).mul hr).integrable_of_hasCompactSupport
      ((hq'.mul_left (f:=fun _ => (2:ℝ))).mul_right).mul_right
  have h₂ : Integrable p₂ := (hq.mul (hr.pow 2)).integrable_of_hasCompactSupport hq'.mul_right
  have heq : (fun e => moment (weight W j e) g k) =
      fun e => (∫ x, p₀ x)+e*(∫ x, p₁ x)+e^2*(∫ x, p₂ x) := by
    funext e
    unfold moment
    have H : (fun x : ℝ => (x^2)^k*g x*weight W j e x^2)=
        fun x => p₀ x+e*p₁ x+e^2*p₂ x := by
      funext x
      simp only [p₀,p₁,p₂,q,l,r,weight,factor]
      ring
    rw [H]
    have h₀₁ : Integrable (fun x => p₀ x+e*p₁ x) := h₀.add (h₁.const_mul e)
    rw [integral_add h₀₁ (h₂.const_mul (e^2)),integral_add h₀ (h₁.const_mul e),
      integral_const_mul,integral_const_mul]
  rw [heq]
  fun_prop

theorem mat_entry_cont (W : ℝ → ℝ) (hW : Continuous W) (j : ℕ) (k i : Fin (j+1)) :
    Continuous (fun e => mat W j e k i) :=
  moment_cont hW (χ_smooth j i).continuous (χ_compact j i) _ _
theorem rhs_entry_cont (W : ℝ → ℝ) (hW : Continuous W) (j : ℕ) (k : Fin (j+1)) :
    Continuous (fun e => rhs W j e k) :=
  (moment_cont hW (χ₀_smooth j).continuous (χ₀_compact j) _ _).neg

theorem det_cont {n : ℕ} (T : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i j, Continuous fun e => T e i j) :
    Continuous fun e => (T e).det := by
  classical
  simp only [Matrix.det_apply]
  apply continuous_finsetSum
  intro σ _
  exact (continuous_finsetProd _ (fun i _ => hT _ _)).const_smul _

theorem aa_cont (W : ℝ → ℝ) (hW : Continuous W) (j : ℕ) :
    Continuous (aa W j) := det_cont _ (mat_entry_cont W hW j)

theorem cc_cont (W : ℝ → ℝ) (hW : Continuous W) (j : ℕ) (i : Fin (j+1)) :
    Continuous (fun e => cc W j e i) := by
  simp only [cc,Matrix.cramer_apply]
  apply det_cont
  intro k l
  by_cases h : l=i
  · subst l
    simpa using rhs_entry_cont W hW j k
  · simpa [Matrix.updateCol_apply,h] using mat_entry_cont W hW j k l

def coeffBound (W : ℝ → ℝ) (j : ℕ) (e : ℝ) : ℝ := |aa W j e|+∑ i,|cc W j e i|

theorem coeffBound_cont (W : ℝ → ℝ) (hW : Continuous W) (j : ℕ) :
    Continuous (coeffBound W j) :=
  (aa_cont W hW j).abs.add (continuous_finsetSum _ (fun i _ => (cc_cont W hW j i).abs))

theorem near_coefficients (W : ℝ → ℝ) (hW : Continuous W) (hpos : ∀ x, 0<W x) (j : ℕ) :
    ∃ (δ K a : ℝ), 0<δ ∧ 0<K ∧ 0<a ∧
      ∀ e, |e|<δ → coeffBound W j e≤K ∧ a≤|aa W j e| := by
  let a := |aa W j 0|/2
  let K := coeffBound W j 0+1
  have ha0 : 0 < |aa W j 0| := abs_pos.mpr (mat_det_nonzero hW hpos j)
  have ha : 0<a := by dsimp [a]; positivity
  have hK0 : 0≤coeffBound W j 0 :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK : 0<K := by dsimp [K]; linarith
  have ev₁ : ∀ᶠ e in 𝓝 (0:ℝ), coeffBound W j e<K :=
    (coeffBound_cont W hW j).continuousAt.eventually_lt continuousAt_const (by dsimp [K]; linarith)
  have ev₂ : ∀ᶠ e in 𝓝 (0:ℝ), a < |aa W j e| :=
    continuousAt_const.eventually_lt (aa_cont W hW j).abs.continuousAt (by dsimp [a]; linarith)
  have hh : {e : ℝ | coeffBound W j e<K ∧ a < |aa W j e|} ∈ 𝓝 (0:ℝ) := ev₁.and ev₂
  obtain ⟨δ,hδ,hhδ⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,K,a,hδ,hK,ha,fun e he => ?_⟩
  have he' : e∈Metric.ball (0:ℝ) δ := by simpa [Metric.mem_ball,Real.dist_eq] using he
  exact ⟨(hhδ he').1.le,(hhδ he').2.le⟩

end
end Jackson
