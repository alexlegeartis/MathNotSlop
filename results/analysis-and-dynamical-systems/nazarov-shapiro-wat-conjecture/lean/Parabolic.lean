import JuliaGeom
import Interior
import Phase
import Mathlib.Analysis.Complex.CauchyIntegral
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

def ψ (φ:ℂ→ℂ) (t:ℝ) (z:ℂ) : ℂ := cis t*φ z

def xf (a:ℂ→ℂ) (t:ℝ) (n:ℕ) : ℂ := a (w n t)

theorem ψ_map {φ:ℂ→ℂ} (hf:DiskMap φ) (t:ℝ) : DiskMap (ψ φ t) := by
  refine ⟨(differentiableOn_const (c:=cis t)).mul hf.1,?_⟩
  intro z hz
  apply disk_mem.2
  rw [ψ,norm_mul,cis_norm,one_mul]
  exact disk_mem.1 (hf.2 hz)

theorem ψ_zero_ne {φ:ℂ→ℂ} (h0:φ 0≠0) (t:ℝ) : ψ φ t 0≠0 := mul_ne_zero (cis_ne t) h0

theorem ψ_deriv (φ:ℂ→ℂ) (t:ℝ) (z:ℂ) : deriv (ψ φ t) z=cis t*deriv φ z := deriv_const_mul_field _

theorem xf_root {φ a:ℂ→ℂ} (h:FixData φ a) (t:ℝ) (n:ℕ) : xf a t n=(r n:ℂ)*ψ φ t (xf a t n) := by
  unfold xf ψ
  have H := (h.root _ (w_disk n t)).2
  rw [w,mul_assoc] at H; exact H

theorem xf_disk {φ a:ℂ→ℂ} (h:FixData φ a) (t:ℝ) (n:ℕ) : xf a t n∈disk := (h.root _ (w_disk n t)).1

theorem xf_radius {φ a:ℂ→ℂ} (hf:DiskMap φ) (h:FixData φ a) (t:ℝ) (n:ℕ) : ‖xf a t n‖<r n := by
  have hne : w n t≠0 := mul_ne_zero (by exact_mod_cast (r_pos n).ne') (cis_ne _)
  have H := fixed_norm h hf (w_disk n t) hne
  rwa [w_norm] at H

theorem xf_unique {φ a:ℂ→ℂ} (h:FixData φ a) (t:ℝ) (n:ℕ) (y:ℂ) (hy:‖y‖<1) (he:y=(r n:ℂ)*ψ φ t y) :
  y=xf a t n := by
  apply h.unique _ (w_disk n t) y (disk_mem.2 hy)
  simpa [w,ψ,mul_assoc] using he

theorem F_seq (φ a:ℂ→ℂ) (t:ℝ) (n:ℕ) :
    boundaryF φ a (w n t)=1/(1-(r n:ℂ)*deriv (ψ φ t) (xf a t n)) := by
  rw [boundaryF,ψ_deriv,xf,w,mul_assoc]

theorem F_finite_contra {φ a:ℂ→ℂ} {t:ℝ} {d:ℂ} (hne:d≠1)
    (hd:Tendsto (fun n=>deriv (ψ φ t) (xf a t n)) atTop (𝓝 d))
    (hdiv:Tendsto (fun n=>(boundaryF φ a (w n t)).re) atTop atTop) : False := by
  have hr' : Tendsto (fun n => (r n:ℂ)) atTop (𝓝 (1:ℂ)) := by simpa using r_lim.ofReal
  have Hden := (tendsto_const_nhds (x:=(1:ℂ))).sub (hr'.mul hd)
  rw [one_mul] at Hden
  have H := (tendsto_const_nhds (x:=(1:ℂ))).div Hden (sub_ne_zero.mpr hne.symm)
  have HF : Tendsto (fun n=>boundaryF φ a (w n t)) atTop (𝓝 (1/(1-d))) := H.congr' (Eventually.of_forall (fun n=>(F_seq φ a t n).symm))
  have HR := Complex.continuous_re.continuousAt.tendsto.comp HF
  exact (not_tendsto_nhds_of_tendsto_atTop hdiv _ HR)

theorem derivative_analytic {φ:ℂ→ℂ} (hf:DiskMap φ) : AnalyticOnNhd ℂ (deriv φ) disk :=
  (hf.1.analyticOnNhd disk_open).deriv

theorem parabolic_analytic {φ:ℂ→ℂ} (hf:DiskMap φ) : DifferentiableOn ℂ (parabolicTest φ) disk := by
  exact (differentiableOn_id.mul (derivative_analytic hf).differentiableOn).sub hf.1

theorem parabolic_angular {φ:ℂ→ℂ} {t:ℝ} {η:ℂ} (hψ:Angular (ψ φ t) η η)
  (hd:Angular (deriv (ψ φ t)) η (1:ℂ)) : Angular (parabolicTest φ) η 0 := by
  intro C hC
  have hZ : Tendsto (fun z:ℂ=>z) (𝓝[cone η C] η) (𝓝 η) := nhdsWithin_le_nhds
  have H := (hZ.mul (hd C hC)).sub (hψ C hC)
  rw [mul_one,sub_self] at H
  have H' := H.const_mul ((cis t)⁻¹)
  rw [mul_zero] at H'
  apply H'.congr'
  exact Eventually.of_forall (fun z=>by
    change (cis t)⁻¹*(z*deriv (ψ φ t) z-ψ φ t z)=parabolicTest φ z
    rw [ψ_deriv,ψ,parabolicTest]
    field_simp [cis_ne t] <;> ring)

theorem parabolic_of_divergence {φ a:ℂ→ℂ} {μ:Measure ℝ} (hf:DiskMap φ) (h0:φ 0≠0) (h:FixData φ a)
    (rep:LogRep a μ) (ha:NullSingletonClass μ) (dw:BoundaryDW) (ip:InteriorDerivativePrior)
    {t:ℝ} (ht:t∈angles) (hdiv:Tendsto (fun n=>(boundaryF φ a (w n t)).re) atTop atTop) :
    Angular (parabolicTest φ) (cis (θ μ (deriv a 0) t)) 0 := by
  have hψ := ψ_map hf t
  let x := xf a t
  by_cases hh:∃ p∈disk, ψ φ t p=p
  · obtain ⟨p,hp,hfix⟩ := hh
    have hp0 : p≠0 := by intro H; subst p; exact ψ_zero_ne h0 t hfix
    have hd := ip (ψ φ t) hψ ⟨0,zero_disk,ψ_zero_ne h0 t⟩ p hp hfix
    have hlim : Tendsto x atTop (𝓝 p) := InteriorApprox.limit (fun z hz=>(hψ.1 z (disk_mem.2 hz)).differentiableAt (disk_open.mem_nhds (disk_mem.2 hz)))
      (disk_mem.1 hp) hp0 hfix hd r_lim (fun n y hy he=>xf_unique h t n y hy he)
    have hD := ((derivative_analytic hψ p hp).continuousAt.tendsto.comp hlim)
    exact (F_finite_contra hd hD hdiv).elim
  · have hn : ∀z∈disk,z≠ψ φ t z := fun z hz H=>hh ⟨z,hz,H.symm⟩
    have HN : Tendsto (fun n=>‖x n‖) atTop (𝓝 1) := DiskEscape.escape (fun n=>disk_mem.1 (xf_disk h t n)) r_lim (xf_root h t)
      (fun z hz=>((hψ.1 z (disk_mem.2 hz)).differentiableAt (disk_open.mem_nhds (disk_mem.2 hz))).continuousAt) (fun z hz=>hn z (disk_mem.2 hz))
    obtain ⟨η,hη,κ,hk0,hk1,hJ,hA,hDA⟩ := dw (ψ φ t) hψ hn
    have hXL := norm_boundary_limit hη hJ hk1 (xf_disk h t) (xf_radius hf h t) (xf_root h t) HN
    have hYL := phase_boundary_limit rep ha ht HN
    have hEq : η=cis (θ μ (deriv a 0) t) := tendsto_nhds_unique hXL hYL
    have hk : κ=1 := by
      by_contra hnκ
      have hklt : κ<1 := lt_of_le_of_ne hk1 hnκ
      obtain ⟨C,hC,hcone⟩ := julia_cone hη hJ hk0.le hklt (xf_disk h t) (xf_radius hf h t) (xf_root h t)
      have Hd := angle_sequence hDA hXL hC hcone
      exact F_finite_contra (by exact_mod_cast hnκ) Hd hdiv
    rw [hk,Complex.ofReal_one] at hDA
    rw [←hEq]
    exact parabolic_angular hA hDA

end
end WAT
