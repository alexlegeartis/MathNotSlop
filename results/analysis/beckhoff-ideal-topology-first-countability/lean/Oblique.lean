import Weak
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
def oblique (u : ℕ→Sphere H) (v : H) (n : ℕ) : H→ₗ[ℂ]H :=
  projection (u n).val ((u n).val-v) ⟪(u n).val-v,(u n).val⟫_ℂ
theorem oblique_tendsto (u : ℕ→Sphere H) (v : H) (hv : ‖v‖<1)
    (h : ∀ y : H, Tendsto (fun n => ⟪y,(u n).val⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ))
    (y : H) : Tendsto (fun n => oblique u v n y) atTop (𝓝 y) := by
  have hn : (1:ℂ)-⟪v,v⟫_ℂ≠0 := by
    rw [inner_self_eq_norm_sq_to_K]
    intro he
    have hr := congrArg Complex.re he
    change (1-(‖v‖:ℂ)^2).re=(0:ℂ).re at hr
    simp [pow_two,Complex.mul_re] at hr
    nlinarith only [hr,hv,norm_nonneg v]
  have hc := (inner_diff_tendsto u v h y).div (denom_tendsto u v (h v)) hn
  rw [zero_div] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : (fun n => ‖oblique u v n y-y‖) = fun n =>
      ‖⟪(u n).val-v,y⟫_ℂ / ⟪(u n).val-v,(u n).val⟫_ℂ‖ := by
    funext n
    unfold oblique
    rw [projection_apply,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,(u n).2,mul_one]
  rw [he]
  have hnorm := hc.norm
  rw [norm_zero] at hnorm
  exact hnorm
theorem denom_eventually (u : ℕ→Sphere H) (v : H) (hv : ‖v‖<1)
    (h : ∀ y : H, Tendsto (fun n => ⟪y,(u n).val⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ)) :
    ∃ r : ℝ, 0<r ∧ ∃ N : ℕ, ∀ n≥N, r≤‖⟪(u n).val-v,(u n).val⟫_ℂ‖ := by
  have hp : 0<1-‖v‖^2 := by nlinarith only [hv,norm_nonneg v]
  let r := (1-‖v‖^2)/2
  have hr : 0<r := by unfold r; positivity
  have hd := (denom_tendsto u v (h v)).norm
  have he : ‖(1:ℂ)-⟪v,v⟫_ℂ‖ = 1-‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    have heq : (1:ℂ) - (‖v‖:ℂ)^2 = ((1-‖v‖^2:ℝ):ℂ) := by push_cast; ring
    change ‖(1:ℂ)-(‖v‖:ℂ)^2‖ = _
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [he] at hd
  have hev : ∀ᶠ n in atTop, r < ‖⟪(u n).val-v,(u n).val⟫_ℂ‖ :=
    hd.eventually (Ioi_mem_nhds (show r<1-‖v‖^2 by unfold r; linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  exact ⟨r,hr,N,fun n hn => (hN n hn).le⟩
theorem oblique_kernels_converge (q : QData B H) (u : ℕ→Sphere H) (v : H) (hv : ‖v‖<1)
    (h : ∀ y : H, Tendsto (fun n => ⟪y,(u n).val⟫_ℂ) atTop (𝓝 ⟪y,v⟫_ℂ)) :
    @Tendsto ℕ (Id B) (fun n => line q (u n)) atTop (@nhds _ (tauInf B) (base q)) := by
  obtain ⟨r,hr,N,hN⟩ := denom_eventually u v hv h
  let L : ℝ := (q.k:ℝ)+1
  let C : ℝ := 1+2/r
  have hC : 1≤C := by
    unfold C
    have hp : 0≤2/r := by positivity
    linarith
  have hL : 0≤L := by unfold L; positivity
  have hT (n : ℕ) : ∀ y, ‖oblique u v (n+N) y‖≤C*‖y‖ := by
    intro y
    have hd := hN (n+N) (Nat.le_add_left N n)
    have hw : ‖(u (n+N)).val-v‖≤2 := by
      exact (norm_sub_le _ _).trans (by rw [(u (n+N)).2]; linarith only [hv])
    exact projection_norm_bound (u (n+N)) (hr.trans_le hd) hw hr hd y
  obtain ⟨k,hk⟩ := choose_k_bound (mul_nonneg (zero_le_one.trans hC) hL)
  have pb (n : ℕ) (a : B) : pLin q.π (oblique u v (n+N)) a≤((k:ℝ)+1)*‖a‖ :=
    (pLin_bound q.π _ hC hL q.bound (hT n) a).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have pbi (a : B) : pLin q.π LinearMap.id a≤((k:ℝ)+1)*‖a‖ :=
    (pLin_bound q.π _ hC hL q.bound (fun y => by simpa using (mul_le_mul_of_nonneg_right hC (norm_nonneg y))) a).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  let p (n : ℕ) := pS q.π (oblique u v (n+N)) k (pb n)
  let p0 := pS q.π LinearMap.id k pbi
  have ht : Tendsto p atTop (𝓝 p0) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    change Tendsto (fun n => ‖scalar (q.π a)‖+‖oblique u v (n+N) (vec (q.π a))‖)
      atTop (𝓝 (‖scalar (q.π a)‖+‖vec (q.π a)‖))
    exact tendsto_const_nhds.add (((oblique_tendsto u v hv h _).comp
      (tendsto_add_atTop_nat N)).norm)
  have hker (n : ℕ) : kerS (p n)=line q (u (n+N)) := by
    apply Subtype.ext
    ext a
    rw [line_mem]
    change a∈(kerS (pS q.π _ k (pb n))).val ↔ _
    rw [pS_mem_ker,oblique,projection_ker (by
      exact norm_pos_iff.mp (hr.trans_le (hN _ (Nat.le_add_left N n))))]
  have hbase : kerS p0=base q := by
    apply Subtype.ext
    ext a
    rw [base_mem]
    change pLin q.π LinearMap.id a=0 ↔ _
    rw [pLin_id,norm_eq_zero]
  letI : TopologicalSpace (Id B) := tauInf B
  have hlim := (kerS_continuous.tendsto p0).comp ht
  rw [hbase] at hlim
  have he : (kerS ∘ p) = fun n => line q (u (n+N)) := funext hker
  rw [he] at hlim
  exact (tendsto_add_atTop_iff_nat N).mp hlim
end
end Beckhoff
