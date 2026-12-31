import Model
namespace Larch
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Filter Topology
set_option maxHeartbeats 150000
lemma lp_eventual_bound {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1≤p)
    {X : ℕ→Ω→ℝ} {Z : Ω→ℝ} (hX : ∀ n,MemLp (X n) p μ) (hZ : MemLp Z p μ)
    (h : convergesLp μ p X Z) :
    ∀ᶠ n in atTop,eLpNorm (X n) p μ≤1+eLpNorm Z p μ := by
  unfold convergesLp at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞)<1))] with n hn
  have H := eLpNorm_add_le ((hX n).sub hZ).aestronglyMeasurable hZ.aestronglyMeasurable hp
  have He : (X n-Z)+Z=X n := by abel
  rw [He] at H
  exact H.trans (add_le_add_left hn.le _)

lemma lp_mul_cont {μ : Measure Ω} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hp : 1≤p) (hq : 1≤q) (hr : 1≤r)
    {X V : ℕ→Ω→ℝ} {Z W : Ω→ℝ}
    (hX : ∀ n,MemLp (X n) p μ) (hV : ∀ n,MemLp (V n) q μ)
    (hZ : MemLp Z p μ) (hW : MemLp W q μ)
    (h : convergesLp μ p X Z) (k : convergesLp μ q V W) :
    (∀ n,MemLp (fun x=>X n x*V n x) r μ)∧MemLp (fun x=>Z x*W x) r μ∧
      convergesLp μ r (fun n x=>X n x*V n x) (fun x=>Z x*W x) := by
  refine ⟨fun n=>(hV n).mul' (r:=r) (hX n),hW.mul' (r:=r) hZ,?_⟩
  let B:=1+eLpNorm W q μ
  have hB : B≠⊤ := (ENNReal.add_lt_top.2 ⟨by norm_num,hW.eLpNorm_lt_top⟩).ne
  have H₁ : Tendsto (fun n=>eLpNorm (fun x=>X n x-Z x) p μ*B) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hB)
  have H₂ : Tendsto (fun n=>eLpNorm Z p μ*eLpNorm (fun x=>V n x-W x) q μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul k (Or.inr hZ.eLpNorm_lt_top.ne)
  have H : Tendsto (fun n=>eLpNorm (fun x=>X n x-Z x) p μ*B+eLpNorm Z p μ*eLpNorm (fun x=>V n x-W x) q μ) atTop (𝓝 0) := by
    simpa using H₁.add H₂
  unfold convergesLp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H (Eventually.of_forall (fun n=>zero_le))
  filter_upwards [lp_eventual_bound hq hV hW k] with n hn
  change eLpNorm (fun x=>X n x*V n x-Z x*W x) r μ≤eLpNorm (fun x=>X n x-Z x) p μ*B+eLpNorm Z p μ*eLpNorm (fun x=>V n x-W x) q μ
  have m₁ : MemLp ((X n-Z)*V n) r μ := (hV n).mul (r:=r) ((hX n).sub hZ)
  have m₂ : MemLp (Z*(V n-W)) r μ := ((hV n).sub hW).mul (r:=r) hZ
  have E : (fun x=>X n x*V n x-Z x*W x)=((X n-Z)*V n)+(Z*(V n-W)) := by
    funext x; simp [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]; ring
  rw [E]
  calc
    _ ≤ eLpNorm ((X n-Z)*V n) r μ+eLpNorm (Z*(V n-W)) r μ :=
      eLpNorm_add_le m₁.aestronglyMeasurable m₂.aestronglyMeasurable hr
    _ ≤ eLpNorm (fun x=>X n x-Z x) p μ*eLpNorm (V n) q μ+
        eLpNorm Z p μ*eLpNorm (fun x=>V n x-W x) q μ := by
      have h₁ := eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) (hV n).aestronglyMeasurable ((hX n).sub hZ).aestronglyMeasurable
      have h₂ := eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) ((hV n).sub hW).aestronglyMeasurable hZ.aestronglyMeasurable
      exact add_le_add h₁ h₂
    _ ≤ _ := by gcongr

theorem square_continuity : SquareContinuity := by
  intro μ hμ X Z hX hZ h
  letI : ENNReal.HolderTriple 8 8 4 := ⟨by
    rw [← ENNReal.coe_ofNat 8, ← ENNReal.coe_ofNat 4]
    rw [← ENNReal.coe_inv (by norm_num : (8:ℝ≥0)≠0), ← ENNReal.coe_inv (by norm_num : (4:ℝ≥0)≠0), ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num⟩
  simpa only [pow_two] using lp_mul_cont (r:=4) (by norm_num) (by norm_num) (by norm_num)
    hX hX hZ hZ h h

lemma lp_integral_cont {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ→Ω→ℝ} {Z : Ω→ℝ}
    (hX : ∀ n,MemLp (X n) 1 μ) (hZ : MemLp Z 1 μ)
    (h : convergesLp μ 1 X Z) :
    Tendsto (fun n=>∫ x,X n x ∂μ) atTop (𝓝 (∫ x,Z x ∂μ)) := by
  apply tendsto_iff_edist_tendsto_0.2
  unfold convergesLp at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n=>zero_le)
  intro n
  have H := edist_integral_le_lintegral_edist ((hX n).integrable (le_refl _)) (hZ.integrable (le_refl _))
  change edist (∫ x,X n x ∂μ) (∫ x,Z x ∂μ)≤eLpNorm (fun x=>X n x-Z x) 1 μ
  rw [eLpNorm_one_eq_lintegral_enorm]
  simpa only [edist_eq_enorm_sub] using H

lemma lp_center_cont {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1≤p) (hpt : p≠⊤)
    {X : ℕ→Ω→ℝ} {Z : Ω→ℝ} (hX : ∀ n,MemLp (X n) p μ) (hZ : MemLp Z p μ)
    (h : convergesLp μ p X Z) :
    (∀ n,MemLp (center μ (X n)) p μ)∧MemLp (center μ Z) p μ∧
      convergesLp μ p (fun n=>center μ (X n)) (center μ Z) := by
  refine ⟨fun n=>(hX n).sub (memLp_const _),hZ.sub (memLp_const _),?_⟩
  have h1 : convergesLp μ 1 X Z := by
    unfold convergesLp at h ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n=>zero_le)
      (fun n=>eLpNorm_le_eLpNorm_of_exponent_le hp ((hX n).sub hZ).aestronglyMeasurable)
  have H := lp_integral_cont (fun n=>(hX n).mono_exponent hp) (hZ.mono_exponent hp) h1
  have Hc : Tendsto (fun n=>‖(∫ x,X n x ∂μ)-(∫ x,Z x ∂μ)‖ₑ) atTop (𝓝 0) := by
    simpa only [edist_eq_enorm_sub] using tendsto_iff_edist_tendsto_0.1 H
  have HT : Tendsto (fun n=>eLpNorm (fun x=>X n x-Z x) p μ+
      ‖(∫ x,X n x ∂μ)-(∫ x,Z x ∂μ)‖ₑ) atTop (𝓝 0) := by
    simpa using h.add Hc
  unfold convergesLp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun n=>zero_le)
  intro n
  change eLpNorm (fun x=>center μ (X n) x-center μ Z x) p μ≤eLpNorm (fun x=>X n x-Z x) p μ+‖(∫ x,X n x ∂μ)-(∫ x,Z x ∂μ)‖ₑ
  have E : (fun x=>center μ (X n) x-center μ Z x) =
      (X n-Z)+(fun _=>-((∫ x,X n x ∂μ)-(∫ x,Z x ∂μ))) := by
    funext x; simp [center,Pi.add_apply,Pi.sub_apply]; ring
  rw [E]
  apply (eLpNorm_add_le ((hX n).sub hZ).aestronglyMeasurable aestronglyMeasurable_const hp).trans
  rw [eLpNorm_const' _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hp)) hpt]
  simp
  have HN : ‖(∫ x,Z x ∂μ)-(∫ x,X n x ∂μ)‖ₑ=‖(∫ x,X n x ∂μ)-(∫ x,Z x ∂μ)‖ₑ := enorm_sub_rev _ _
  rw [HN]
  exact le_rfl

end
end Larch
#print axioms Larch.square_continuity
#print axioms Larch.lp_center_cont
