import HeadRatio

noncomputable section
open Filter
open scoped Topology
namespace Lauritzen

lemma normalDensity_cont : Continuous normalDensity := by unfold normalDensity; fun_prop
lemma normalDensity_zero_pos : 0<normalDensity 0 := by unfold normalDensity; positivity

lemma pmf_center_limit (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (u:ℕ→ℤ)
    (hq:∀ᶠ i in atTop,0<q i) (hn:Tendsto n atTop atTop)
    (hm:Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop)
    (hc:Tendsto (fun i=>((u i:ℝ)-moment 1 (q i) h (n i))/sigma (q i) h (n i)) atTop (𝓝 0)) :
    Tendsto (fun i=>sigma (q i) h (n i)*totalPMF (q i) h (n i) (u i)) atTop (𝓝 (normalDensity 0)) := by
  obtain ⟨E,hEn,hE,hbound⟩:=uniform_local_limit inv gauss h hq hn hm
  have Hg := normalDensity_cont.continuousAt.tendsto.comp hc
  have Hl := Hg.sub hE
  have Hu := Hg.add hE
  simp only [sub_zero,add_zero] at Hl Hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hl Hu
  · filter_upwards [hbound] with i hi
    have H := (abs_le.mp (hi (u i))).1
    change normalDensity (((u i:ℝ)-moment 1 (q i) h (n i))/sigma (q i) h (n i))-E i ≤ _
    linarith
  · filter_upwards [hbound] with i hi
    have H := (abs_le.mp (hi (u i))).2
    change _ ≤ normalDensity (((u i:ℝ)-moment 1 (q i) h (n i))/sigma (q i) h (n i))+E i
    linarith

-- The central ratio tends to one even for q_n unbounded. No uniformity in q
-- is assumed beyond the established full local limit theorem.
theorem tilted_ratio_limit (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {q:ℕ→ℝ} {n t:ℕ→ℕ} (k s:ℕ)
    (hq:∀ᶠ i in atTop,0<q i) (hn:Tendsto n atTop atTop) (ht:Tendsto t atTop atTop)
    (hm:∀ᶠ i in atTop,moment 1 (q i) 0 (n i)=(t i:ℝ)) :
    Tendsto (fun i=>totalPMF (q i) k (n i) ((t i:ℤ)-(s:ℤ))/totalPMF (q i) 0 (n i) (t i)) atTop (𝓝 1) := by
  have hm' : Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp ht).congr' (hm.mono fun _ H=>H.symm)
  obtain ⟨hr,hcenter⟩:=head_ratio_aux (q:=q) (n:=n) (t:=t) k s hq hn ht hm
  have H0 : Tendsto (fun i=>(((t i:ℤ):ℝ)-moment 1 (q i) 0 (n i))/sigma (q i) 0 (n i)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm] with i hi
    simp [hi]
  have Hcent : Tendsto (fun i=>((((t i:ℤ)-(s:ℤ)):ℝ)-moment 1 (q i) k (n i))/sigma (q i) k (n i)) atTop (𝓝 0) := by
    apply hcenter.congr'
    filter_upwards [(tendsto_atTop.1 ht) s] with i hi
    push_cast [Nat.cast_sub hi]; rfl
  have Hden := pmf_center_limit inv gauss 0 (fun i=>(t i:ℤ)) hq hn hm' H0
  have Hnum := pmf_center_limit inv gauss k (fun i=>(t i:ℤ)-(s:ℤ)) hq hn hm' (by simpa only [Int.cast_sub] using Hcent)
  have H := (Hnum.div Hden normalDensity_zero_pos.ne').div hr one_ne_zero
  rw [div_self normalDensity_zero_pos.ne',div_one] at H
  apply H.congr'
  filter_upwards [hq,(tendsto_atTop.1 hn) (k+1)] with i hi hni
  change (sigma (q i) k (n i)*totalPMF (q i) k (n i) ((t i:ℤ)-(s:ℤ)) /
    (sigma (q i) 0 (n i)*totalPMF (q i) 0 (n i) (t i)))/(sigma (q i) k (n i)/sigma (q i) 0 (n i)) = _
  have hs0:=sigma_pos hi (show 0<n i by omega)
  have hsk:=sigma_pos hi (show k<n i by omega)
  have hp:=totalPMF_pos hi (show 0<n i by omega) (t i)
  field_simp [hs0.ne',hsk.ne',hp.ne']

theorem atom_limit_of_kernel (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {q:ℕ→ℝ} {n t:ℕ→ℕ} (x:List ℕ) {a:ℝ}
    (hq:∀ᶠ i in atTop,0<q i) (hn:Tendsto n atTop atTop) (ht:Tendsto t atTop atTop)
    (hm:∀ᶠ i in atTop,moment 1 (q i) 0 (n i)=(t i:ℝ))
    (hK:Tendsto (fun i=>kernel (n i) (t i) x) atTop (𝓝 a)) :
    Tendsto (fun i=>productAtom (q i) x) atTop (𝓝 a) := by
  have R:=tilted_ratio_limit inv gauss (q:=q) (n:=n) (t:=t) x.length (stat 0 x) hq hn ht hm
  have H:=hK.div R one_ne_zero
  rw [div_one] at H
  apply H.congr'
  have hpos : ∀ᶠ i in atTop,0<totalPMF (q i) x.length (n i) ((t i:ℤ)-(stat 0 x:ℤ))/totalPMF (q i) 0 (n i) (t i) :=
    R.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hq,(tendsto_atTop.1 hn) (x.length+1),hpos] with i hi hni hp
  change kernel (n i) (t i) x/(totalPMF (q i) x.length (n i) ((t i:ℤ)-(stat 0 x:ℤ))/totalPMF (q i) 0 (n i) (t i))=productAtom (q i) x
  rw [tilt_identity hi (by omega : 0<n i) (by omega : x.length≤n i)]
  exact mul_div_cancel_right₀ _ hp.ne'

end Lauritzen
