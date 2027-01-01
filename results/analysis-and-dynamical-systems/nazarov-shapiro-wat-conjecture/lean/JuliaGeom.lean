import Core
import JuliaScalar
import Escape
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

-- Denjoy--Wolff boundary fixed point and the Julia--Caratheodory inequality.
def Julia (ψ:ℂ→ℂ) (η:ℂ) (κ:ℝ) : Prop := ∀ z∈disk,
  ‖η-ψ z‖^2*(1-‖z‖^2) ≤ κ*‖η-z‖^2*(1-‖ψ z‖^2)

def BoundaryDW : Prop := ∀ ψ:ℂ→ℂ, DiskMap ψ → (∀ z∈disk,z≠ψ z) →
  ∃ η:ℂ, ‖η‖=1 ∧ ∃ κ:ℝ, 0<κ ∧ κ≤1 ∧ Julia ψ η κ ∧
      Angular ψ η η ∧ Angular (deriv ψ) η (κ:ℂ)

def InteriorDerivativePrior : Prop := ∀ ψ:ℂ→ℂ, DiskMap ψ → (∃ z∈disk,ψ z≠z) →
    ∀ p∈disk, ψ p=p → deriv ψ p≠1

theorem norm_rotate {η:ℂ} (hη:‖η‖=1) (x:ℂ) : ‖x/η‖=‖x‖ := by rw [norm_div,hη,div_one]

theorem julia_at_fixed {ψ:ℂ→ℂ} {η x:ℂ} {κ r:ℝ} (hη:‖η‖=1) (hr:0<r) (hx:x∈disk)
    (hf:x=(r:ℂ)*ψ x) (hj:Julia ψ η κ) :
  ‖(r:ℂ)-x/η‖^2*(1-‖x/η‖^2) ≤ κ*‖1-x/η‖^2*(r^2-‖x/η‖^2) := by
  have hη0 : η≠0 := by intro h; rw [h,norm_zero] at hη; norm_num at hη
  have hE : (r:ℂ)-x/η=((r:ℂ)/η)*(η-ψ x) := by nth_rw 1 [hf]; field_simp <;> ring
  have hD : 1-x/η=(η-x)/η := by field_simp <;> ring
  have he : ‖(r:ℂ)-x/η‖ = r*‖η-ψ x‖ := by rw [hE,norm_mul,norm_div,hη,div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hd : ‖1-x/η‖=‖η-x‖ := by rw [hD,norm_div,hη,div_one]
  have hX : ‖x‖=r*‖ψ x‖ := by
    have H := congrArg norm hf
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at H
    exact H
  rw [he,hd,norm_rotate hη]
  calc
    (r*‖η-ψ x‖)^2*(1-‖x‖^2)=r^2*(‖η-ψ x‖^2*(1-‖x‖^2)) := by ring
    _≤r^2*(κ*‖η-x‖^2*(1-‖ψ x‖^2)) := mul_le_mul_of_nonneg_left (hj x hx) (sq_nonneg _)
    _=κ*‖η-x‖^2*(r^2-‖x‖^2) := by rw [hX]; ring

theorem normsq_one_sub (y:ℂ) : ‖1-y‖^2=1-2*y.re+‖y‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply (1-y),Complex.normSq_apply y]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem normsq_real_sub (r:ℝ) (y:ℂ) : ‖(r:ℂ)-y‖^2=r^2-2*r*y.re+‖y‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply ((r:ℂ)-y),Complex.normSq_apply y]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem julia_real_lower {ψ:ℂ→ℂ} {η x:ℂ} {κ r:ℝ} (hη:‖η‖=1) (hr:0<r) (hr1:r<1)
    (hx:x∈disk) (hxr:‖x‖<r) (hf:x=(r:ℂ)*ψ x) (hj:Julia ψ η κ) (hk:κ≤1) :
    ‖x/η‖^2*(1+r)/(r+‖x/η‖^2) ≤ (x/η).re := by
  have H := julia_at_fixed hη hr hx hf hj
  rw [normsq_real_sub,normsq_one_sub] at H
  have hu : ‖x/η‖^2≤r^2 := by rw [norm_rotate hη]; nlinarith [norm_nonneg x]
  exact JuliaScalar.re_lower hr hr1 (sq_nonneg _) hu hk (by rw [←normsq_one_sub]; positivity) H

theorem julia_dist_upper {ψ:ℂ→ℂ} {η x:ℂ} {κ r:ℝ} (hη:‖η‖=1) (hr:0<r) (hr1:r<1)
    (hx:x∈disk) (hxr:‖x‖<r) (hf:x=(r:ℂ)*ψ x) (hj:Julia ψ η κ) (hk:0≤κ) (hk1:κ<1) :
    ‖x-η‖≤(1-r)/(1-Real.sqrt κ) := by
  let y:=x/η
  have hη0 : η≠0 := by intro h; rw [h,norm_zero] at hη; norm_num at hη
  have hu : ‖y‖^2<r^2 := by dsimp [y]; rw [norm_rotate hη]; nlinarith [norm_nonneg x]
  have ht : ‖1-y‖≤1-r+‖(r:ℂ)-y‖ := by
    have H := norm_add_le ((1:ℂ)-r) ((r:ℂ)-y)
    rw [show (1:ℂ)-r+((r:ℂ)-y)=1-y by ring, show (1:ℂ)-(r:ℂ)=((1-r:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr1)] at H
    exact H
  have hD : ‖1-y‖=‖x-η‖ := by
    dsimp [y]
    rw [show 1-x/η=(η-x)/η by field_simp <;> ring,norm_div,hη,div_one,norm_sub_rev]
  rw [←hD]
  exact JuliaScalar.dist_upper hr hr1 hu hk hk1 (norm_nonneg _) ht (julia_at_fixed hη hr hx hf hj)

theorem norm_boundary_limit {ψ:ℂ→ℂ} {η:ℂ} {κ:ℝ} {x:ℕ→ℂ} (hη:‖η‖=1) (hj:Julia ψ η κ) (hk:κ≤1)
    (hx:∀ n,x n∈disk) (hxr:∀ n,‖x n‖<r n) (hf:∀ n,x n=(r n:ℂ)*ψ (x n))
    (hn:Tendsto (fun n=>‖x n‖) atTop (𝓝 1)) : Tendsto x atTop (𝓝 η) := by
  let y:ℕ→ℂ:=fun n=>x n/η
  have hη0 : η≠0 := by intro h; rw [h,norm_zero] at hη; norm_num at hη
  have hy : Tendsto (fun n=>‖y n‖) atTop (𝓝 (1:ℝ)) := by
    apply hn.congr'; exact Eventually.of_forall (fun n=>(norm_rotate hη (x n)).symm)
  have hs : Tendsto (fun n=>‖y n‖^2) atTop (𝓝 (1:ℝ)) := by simpa using hy.pow 2
  have hnum := hs.mul ((tendsto_const_nhds (x:=(1:ℝ))).add r_lim)
  have hden := r_lim.add hs
  have hlow : Tendsto (fun n=>‖y n‖^2*(1+r n)/(r n+‖y n‖^2)) atTop (𝓝 1) := by
    have H := hnum.div hden (by norm_num : (1:ℝ)+1≠0)
    norm_num at H; exact H
  have hre : Tendsto (fun n=>(y n).re) atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hy
    (fun n=>julia_real_lower hη (r_pos n) (r_lt_one n) (hx n) (hxr n) (hf n) hj hk) (fun n=>Complex.re_le_norm _)
  have HD := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hre.const_mul 2)).add hs
  have Hsq : Tendsto (fun n=>‖1-y n‖^2) atTop (𝓝 0) := by
    have H : Tendsto (fun n=>1-2*(y n).re+‖y n‖^2) atTop (𝓝 (0:ℝ)) := by norm_num at HD; exact HD
    exact H.congr' (Eventually.of_forall (fun n=>(normsq_one_sub (y n)).symm))
  have Hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp Hsq
  have HL : Tendsto (fun n=>‖y n-1‖) atTop (𝓝 (0:ℝ)) := by
    have H : Tendsto (fun n=>√(‖1-y n‖^2)) atTop (𝓝 (0:ℝ)) := by simpa [Function.comp_def] using Hnorm
    apply H.congr'
    exact Eventually.of_forall (fun n=>by change √(‖1-y n‖^2)=‖y n-1‖; rw [Real.sqrt_sq (norm_nonneg _),norm_sub_rev])
  have H := tendsto_iff_norm_sub_tendsto_zero.2 HL
  have HH := H.mul_const η
  have hxy : ∀ n,y n*η=x n := fun n=>div_mul_cancel₀ _ hη0
  simpa [hxy] using HH

theorem angle_sequence {f:ℂ→ℂ} {η L:ℂ} (ha:Angular f η L) {x:ℕ→ℂ}
    (hx:Tendsto x atTop (𝓝 η)) {C:ℝ} (hC:0<C) (hcone:∀ n,x n∈cone η C) : Tendsto (fun n=>f (x n)) atTop (𝓝 L) := by
  exact (ha C hC).comp (tendsto_nhdsWithin_iff.2 ⟨hx,Eventually.of_forall hcone⟩)

theorem julia_cone {ψ:ℂ→ℂ} {η:ℂ} {κ:ℝ} {x:ℕ→ℂ} (hη:‖η‖=1) (hj:Julia ψ η κ) (hk:0≤κ) (hk1:κ<1)
    (hx:∀ n,x n∈disk) (hxr:∀ n,‖x n‖<r n) (hf:∀ n,x n=(r n:ℂ)*ψ (x n)) :
    ∃ C>0, ∀ n,x n∈cone η C := by
  have hs : 0<1-Real.sqrt κ := by nlinarith [Real.sq_sqrt hk,Real.sqrt_nonneg κ]
  refine ⟨1/(1-Real.sqrt κ),by positivity,?_⟩
  intro n
  refine ⟨hx n,?_⟩
  have H := julia_dist_upper hη (r_pos n) (r_lt_one n) (hx n) (hxr n) (hf n) hj hk hk1
  exact H.trans (by rw [one_div,mul_comm,←div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by linarith [hxr n]) hs.le)

end
end WAT
