import Estimators

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped Topology BigOperators
namespace Pickands

def gap3 (a b c:ℝ):ℝ:=(a^2+b^2+c^2)/3-((a+b+c)/3)^2
lemma gap3_identity (a b c:ℝ):
    gap3 a b c=((a-b)^2+(a-c)^2+(b-c)^2)/9:=by unfold gap3; ring

lemma gap3_pos_of_not_all_equal {a b c:ℝ} (hne:¬(a=b ∧ a=c)):0<gap3 a b c:=by
  rw [gap3_identity]
  apply div_pos _ (by norm_num)
  by_contra! hneg
  have h1:(a-b)^2=0:=le_antisymm (by nlinarith [sq_nonneg (a-c),sq_nonneg (b-c)]) (sq_nonneg _)
  have h2:(a-c)^2=0:=le_antisymm (by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c)]) (sq_nonneg _)
  exact hne ⟨by nlinarith,by nlinarith⟩

/-- The three GP pair evaluations cannot all be equal for three
positive distinct observations. Only the monotonicity in the second
coordinate (at fixed smaller observation) is needed. -/
lemma pair_gap3_pos {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0<c)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c):
    0<gap3 (h a b) (h a c) (h b c):=by
  apply gap3_pos_of_not_all_equal
  rintro ⟨he1,he2⟩
  rcases lt_or_gt_of_ne hab with hab' | hba
  · rcases lt_or_gt_of_ne hac with hac' | hca
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · exact (h_strict_second ha hab' hbc').ne he1
      · exact (h_strict_second ha hac' hcb).ne he1.symm
    · have hlt:=h_strict_second hc hca hab'
      rw [h_symm c a,h_symm c b] at hlt
      exact hlt.ne (he1.symm.trans he2)
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb
    · rcases lt_or_gt_of_ne hac with hac' | hca
      · have hlt:=h_strict_second hb hba hac'
        rw [h_symm b a] at hlt
        exact hlt.ne he2
      · have hlt:=h_strict_second hb hbc' hca
        rw [h_symm b a] at hlt
        exact hlt.ne he2.symm
    · have hlt:=h_strict_second hc hcb hba
      rw [h_symm c b,h_symm c a] at hlt
      exact hlt.ne (he2.symm.trans he1)

lemma V_three (x:Sample 3):
    V 3 x=(h (x 0) (x 1)+h (x 0) (x 2)+h (x 1) (x 2))/3:=by
  unfold V pairSum
  simp only [Fin.sum_univ_three]
  norm_num [Nat.choose,show (0:Fin 3)<2 by decide,show (1:Fin 3)<2 by decide,show (2:Fin 3)≠0 by decide]

lemma U_three (x:Sample 3):
    U 3 x=K (x 0) (x 1) (x 2):=by
  unfold U tripleSum
  simp only [Fin.sum_univ_three]
  norm_num [Nat.choose,show (0:Fin 3)<2 by decide,show (1:Fin 3)<2 by decide,show (2:Fin 3)≠0 by decide]

lemma mean_pos_of_ae_pos {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {f:Ω→ℝ} (hf:Integrable f μ) (hp:∀ᵐ x ∂μ,0<f x):0<mean μ f:=by
  have hn:∀ᵐ x ∂μ,0≤f x:=hp.mono (fun _ h=>h.le)
  by_contra! hneg
  have he:mean μ f=0:=le_antisymm hneg (integral_nonneg_of_ae hn)
  have hz:= (integral_eq_zero_iff_of_nonneg_ae hn hf).mp he
  obtain ⟨x,hx,hx0⟩:=(hp.and hz).exists
  exact hx.ne' hx0

/-- Strict finite-sample comparison at n=3 for every real shape:
averaging three distinct pair evaluations has strictly smaller second
moment than any one, and the triple kernel has that pair's second moment. -/
theorem strict_three (E:KnownExp) (γ:ℝ):
    variance (gpSample 3 γ) (V 3)<variance (gpSample 3 γ) (U 3):=by
  let μ:=expSample 3
  letI := E.sample_prob 3
  let A:Sample 3→ℝ :=pairF γ 0 1
  let B:Sample 3→ℝ :=pairF γ 0 2
  let D:Sample 3→ℝ :=pairF γ 1 2
  let T:Sample 3→ℝ :=tripleF γ 0 1 2
  let P:Sample 3→ℝ :=V 3∘couple γ
  have ha:L2 μ A:=(pair_kernel E γ (show (0:Fin 3)≠1 by decide)).1
  have hb:L2 μ B:=(pair_kernel E γ (show (0:Fin 3)≠2 by decide)).1
  have hd:L2 μ D:=(pair_kernel E γ (show (1:Fin 3)≠2 by decide)).1
  have hT:=triple_pair_moments E γ (show (0:Fin 3)≠1 by decide)
    (show (0:Fin 3)≠2 by decide) (show (1:Fin 3)≠2 by decide)
  have hT2:=triple_pair_moments E γ (show (0:Fin 3)≠2 by decide)
    (show (0:Fin 3)≠1 by decide) (show (2:Fin 3)≠1 by decide)
  have hT3:=triple_pair_moments E γ (show (1:Fin 3)≠2 by decide)
    (show (1:Fin 3)≠0 by decide) (show (2:Fin 3)≠0 by decide)
  have hsym2:tripleF γ (0:Fin 3) 2 1=T:=by
    funext x; unfold tripleF T; exact K_swap23 _ _ _
  have hsym3:tripleF γ (1:Fin 3) 2 0=T:=by
    funext x; unfold tripleF T; rw [K_swap23 _ _ _,K_swap12 _ _ _]; rfl
  rw [hsym2] at hT2
  rw [hsym3] at hT3
  have hA2:mean μ (fun x=>A x^2)=mean μ (fun x=>T x^2):=hT.2.2.symm
  have hB2:mean μ (fun x=>B x^2)=mean μ (fun x=>T x^2):=hT2.2.2.symm
  have hD2:mean μ (fun x=>D x^2)=mean μ (fun x=>T x^2):=hT3.2.2.symm
  have hP : P = fun x=>(A x+B x+D x)/3:=by
    funext x; exact V_three (couple γ x)
  have hU : U 3∘couple γ=T:=by
    funext x; exact U_three (couple γ x)
  have hPi:L2 μ P:=V_coupled_L2 E 3 γ
  let H : Sample 3→ℝ := fun x=>gap3 (A x) (B x) (D x)
  have hH : H=fun x=>(A x^2+B x^2+D x^2)/3-P x^2:=by
    rw [hP]; rfl
  have hsum := (ha.2.add hb.2).add hd.2
  have hsum3 : Integrable (fun x=>(A x^2+B x^2+D x^2)/3) μ:=by
    simpa [div_eq_mul_inv,mul_comm] using hsum.const_mul (1/3:ℝ)
  have hHi:Integrable H μ:=by rw [hH]; exact hsum3.sub hPi.2
  have hHa:∀ᵐ x ∂μ,0<H x:=by
    filter_upwards [E.pos_distinct 3] with x hx
    exact pair_gap3_pos (g_pos γ (hx.1 0)) (g_pos γ (hx.1 1)) (g_pos γ (hx.1 2))
      ((g_strictMono γ).injective.ne (hx.2 0 1 (by decide)))
      ((g_strictMono γ).injective.ne (hx.2 0 2 (by decide)))
      ((g_strictMono γ).injective.ne (hx.2 1 2 (by decide)))
  have hp := mean_pos_of_ae_pos μ hHi hHa
  have he : mean μ H=mean μ (fun x=>T x^2)-mean μ (fun x=>P x^2):=by
    rw [hH,mean_sub hsum3 hPi.2]
    have hh:(fun x:Sample 3=>(A x^2+B x^2+D x^2)/3)=
        (fun x=>(1/3:ℝ)*(A x^2+B x^2+D x^2)):=by funext x; ring
    have hsumE : mean μ (fun x=>A x^2+B x^2+D x^2)=
      mean μ (fun x=>A x^2)+mean μ (fun x=>B x^2)+mean μ (fun x=>D x^2):=by
      calc
        _ = mean μ (fun x=>A x^2+B x^2)+mean μ (fun x=>D x^2):=
          mean_add (f:=fun x=>A x^2+B x^2) (g:=fun x=>D x^2) (ha.2.add hb.2) hd.2
        _ = _:=by rw [mean_add ha.2 hb.2]
    rw [hh,mean_smul,hsumE,hA2,hB2,hD2]
    ring
  rw [he] at hp
  have hmeanP : mean μ P=γ:=
    (mean_map (measurable_couple 3 γ) (V_meas 3) (gp_coupling E 3 γ)).trans
      ((V_unbiased E (by norm_num:3≤3)).2 γ).2
  have hmeanT : mean μ T=γ:=by
    rw [←hU,mean_map (measurable_couple 3 γ) (U_meas 3) (gp_coupling E 3 γ)]
    exact ((U_unbiased E (by norm_num:3≤3)).2 γ).2
  rw [←variance_map (measurable_couple 3 γ) (V_meas 3) (gp_coupling E 3 γ),
    ←variance_map (measurable_couple 3 γ) (U_meas 3) (gp_coupling E 3 γ),hU]
  change variance μ P<variance μ T
  unfold variance
  rw [hmeanP,hmeanT]
  linarith

#print axioms strict_three
end Pickands
