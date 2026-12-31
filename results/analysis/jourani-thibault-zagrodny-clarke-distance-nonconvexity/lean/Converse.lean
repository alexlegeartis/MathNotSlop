import Clarke

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If ray values are bounded above by (1-t)^2 C with f(0)=C, then
reversing the ray in the moving base gives a lower bound 2C on the
Clarke upper derivative in the opposite direction. -/
theorem reverse_ray_lower {f : H→ℝ} {v : H} {C a : ℝ} (h0 : f 0=C)
    (hRay : ∀ t : ℝ, 0<t → f (t • v)≤(1-t)^2*C)
    (hu : UpperSlope f 0 (-v) a) : 2*C≤a := by
  let ts : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  let ys : ℕ→H := fun n=>ts n • v
  have ht : Tendsto ts atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n,0<ts n := fun _=>by dsimp [ts]; positivity
  have hy : Tendsto ys atTop (𝓝 0) := by
    have Hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
    simpa [ys] using ht.smul Hc
  have hineq : ∀ n,(2-ts n)*C≤Slope f (ys n) (ts n) (-v) := by
    intro n
    have h := hRay (ts n) (hp n)
    unfold Slope
    rw [show ys n+ts n • (-v)=0 by simp [ys],h0]
    apply (le_div_iff₀ (hp n)).2
    dsimp [ys]
    nlinarith
  have hlim : Tendsto (fun n=>(2-ts n)*C) atTop (𝓝 (2*C)) := by
    have hc : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa using (hc.sub ht).mul_const C
  have hseq := upper_iff_seq.mp hu ys ts hy ht hp
  by_contra! h
  let e := (2*C-a)/3
  have he : 0<e := by dsimp [e]; linarith
  have hl := (tendsto_order.1 hlim).1 (2*C-e) (by linarith)
  obtain ⟨n,hnl,hnu⟩ := (hl.and (hseq e he)).exists
  have hh := hineq n
  dsimp [e] at *
  linarith

namespace Data
variable (d : Data H)

theorem top_eigen_boundary {v : H} (hv : v≠0) (hAv : d.A v=d.M • v) :
    ∃ z∈d.S, d.A z=d.M • z ∧ q z=1/d.M := by
  have hq : 0<quad d.A v := (mul_pos d.cpos (by unfold q; positivity)).trans_le (d.lower v)
  let z := (Real.sqrt (quad d.A v))⁻¹ • v
  have hz : z∈d.S := by
    change quad d.A ((Real.sqrt (quad d.A v))⁻¹ • v)=1
    rw [quad_smul]
    have hs := Real.sq_sqrt hq.le
    have hn := Real.sqrt_ne_zero'.mpr hq
    field_simp [hn]
    nlinarith
  have hAz : d.A z=d.M • z := by
    simp [z,hAv,smul_smul,mul_comm]
  have hqz : quad d.A z=d.M*q z := by
    rw [quad,hAz,real_inner_smul_left,real_inner_self_eq_norm_sq,q]
  have hqz' : quad d.A z=1 := hz
  have hQ : q z=1/d.M := (eq_div_iff d.Mpos.ne').2 (by nlinarith)
  exact ⟨z,hz,hAz,hQ⟩

theorem dist_zero_lower : 1/d.M≤distSq d.S 0 := by
  apply le_distSq d.nonempty_S
  intro z hz
  have H := d.upper z
  rw [show quad d.A z=1 from hz] at H
  rw [dist_zero_left]
  exact (div_le_iff₀ d.Mpos).2 (by simpa [q,mul_comm] using H)

theorem dist_zero_eq_of_boundary {z : H} (hz : z∈d.S) (hq : q z=1/d.M) :
    distSq d.S 0=1/d.M := by
  apply le_antisymm _ d.dist_zero_lower
  have H := distSq_le (x:=(0:H)) hz
  rwa [dist_zero_left,←q,hq] at H

theorem dist_ray_upper {z : H} (hz : z∈d.S) (hq : q z=1/d.M) (t : ℝ) :
    distSq d.S (t • z)≤(1-t)^2*(1/d.M) := by
  have H := distSq_le (x:=t • z) hz
  rw [dist_eq_norm,show t • z-z=(t-1) • z by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←q,hq] at H
  convert H using 1 <;> ring

/-- If the top value is an eigenvalue, singleton Clarke subdifferential
at zero is impossible. The reverse-ray argument honors the true moving
base in the Clarke derivative. -/
theorem top_eigen_not_singleton (cs : ClarkeSupport H) {v : H}
    (hv : v≠0) (hAv : d.A v=d.M • v) :
    ¬ ∃ g : H, ClarkeSubdiff (distSq d.S) 0={g} := by
  obtain ⟨z,hz,hAz,hq⟩ := d.top_eigen_boundary hv hAv
  have h0 := d.dist_zero_eq_of_boundary hz hq
  have hqneg : q (-z)=1/d.M := by simpa [q] using hq
  intro h
  obtain ⟨g,hg⟩ := h
  have hup (w : H) : UpperSlope (distSq d.S) 0 w ⟪g,w⟫ := by
    apply cs (distSq d.S) 0 (distSq_locallyLipschitz d.S 0) w _
    intro ξ hξ
    rw [hg,mem_singleton_iff] at hξ
    simp [hξ]
  have h1 := reverse_ray_lower h0 (fun t _=>d.dist_ray_upper hz hq t) (hup (-z))
  have h2 := reverse_ray_lower h0 (fun t _=>d.dist_ray_upper (d.neg_mem_S hz) hqneg t)
    (show UpperSlope (distSq d.S) 0 (-(-z)) ⟪g,z⟫ by simpa using hup z)
  rw [inner_neg_right] at h1
  have he := one_div_pos.mpr d.Mpos
  linarith

/-- The full spectral criterion for every uniformly positive bounded
self-adjoint operator, no condition on nearest-point existence. -/
theorem spectral_iff (wc : WeakCompactness H) (cs : ClarkeSupport H) :
    (∀ x : H,∃ g : H, ClarkeSubdiff (distSq d.S) x={g}) ↔ d.NoTopEigen := by
  constructor
  · intro h
    intro v hAv
    by_contra hv
    exact d.top_eigen_not_singleton cs hv hAv (h 0)
  · intro hne x
    exact ⟨_,d.clarke_singleton wc hne x⟩

/-- Convexity of the conjugate, with bounded effective domain K. -/
theorem val_convex : ConvexOn ℝ univ d.val := by
  refine ⟨convex_univ,?_⟩
  intro p hp r hr a b ha hb hab
  apply csSup_le (d.obj_image_nonempty (a • p+b • r))
  rintro c ⟨z,hz,rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (d.obj_le_val p hz) ha
  have h2 := mul_le_mul_of_nonneg_left (d.obj_le_val r hz) hb
  have hEq : d.obj (a • p+b • r) z=a*d.obj p z+b*d.obj r z := by
    unfold obj
    simp only [inner_add_left,real_inner_smul_left]
    linear_combination (d.F z)*hab
  rw [hEq]
  simp only [smul_eq_mul]
  linarith

def ConvexSubdiff (f : H→ℝ) (x : H) : Set H :=
  {z | ∀ w : H, ⟪z,w-x⟫≤f w-f x}

/-- The unique optimizer is exactly the convex conjugate subgradient.
This follows directly from convex support and strict directional limit. -/
theorem val_convex_subdiff (wc : WeakCompactness H) (hne : d.NoTopEigen) (p : H) :
    ConvexSubdiff d.val p={d.optim wc p} := by
  ext ξ
  rw [mem_singleton_iff]
  constructor
  · intro hξ
    have HH : ∀ v : H, ⟪ξ,v⟫≤⟪v,d.optim wc p⟫ := by
      intro v
      let ts : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
      have ht : Tendsto ts atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hp : ∀ n,0<ts n := fun _=>by dsimp [ts]; positivity
      have hlim := d.val_strict wc hne p v (fun _=>p) ts tendsto_const_nhds ht hp
      apply ge_of_tendsto' hlim
      intro n
      have h := hξ (p+ts n • v)
      rw [show p+ts n • v-p=ts n • v by abel,real_inner_smul_right] at h
      exact (le_div_iff₀ (hp n)).2 (by simpa [mul_comm] using h)
    have H := HH (ξ-d.optim wc p)
    rw [real_inner_comm (d.optim wc p) (ξ-d.optim wc p),←sub_nonpos,←inner_sub_left,real_inner_self_eq_norm_sq] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ-d.optim wc p)]))
  · rintro rfl
    intro w
    have H := (d.val_diff_bounds wc p w).1
    simpa [real_inner_comm] using H

end Data

/-- Explicit Hilbert norm uniform Gâteaux differentiability.
The stronger uniform error bound is established on the entire unit sphere. -/
def UniformGateauxNorm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ v : H, ∀ ε>0, ∃ δ>0, ∀ (x : H) (t : ℝ),
    ‖x‖=1 → 0 < |t| → |t| < δ →
    |(‖x+t • v‖-1)/t-⟪x,v⟫| ≤ ε

theorem hilbert_uniformGateaux : UniformGateauxNorm H := by
  intro v ε hε
  let C := 2*‖v‖^2+1
  have hC : 0<C := by dsimp [C]; positivity
  let δ := ε/C
  refine ⟨δ,div_pos hε hC,?_⟩
  intro x t hx ht htδ
  let L := ‖x+t • v‖
  let b := ⟪x,v⟫
  have hL : 0≤L := norm_nonneg _
  have hn := ht.ne'
  have htne : t≠0 := by intro h; simp [h] at ht
  have hden : 0<L+1 := by linarith
  have hsq : L^2=1+2*t*b+t^2*‖v‖^2 := by
    dsimp [L,b]
    rw [norm_add_sq_real,hx,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hdist : |L-1| ≤ |t| * ‖v‖ := by
    have H := abs_norm_sub_norm_le (x+t • v) x
    rw [hx,show x+t • v-x=t • v by abel,norm_smul,Real.norm_eq_abs] at H
    exact H
  have hb : |b| ≤ ‖v‖ := by simpa [b,hx] using abs_real_inner_le_norm x v
  have hEq : (L-1)/t-b=(b*(1-L)+t*‖v‖^2)/(L+1) := by
    field_simp [htne,hden.ne']
    nlinarith
  change |(L-1)/t-b| ≤ ε
  rw [hEq,abs_div,abs_of_pos hden]
  have hin : |b*(1-L)+t*‖v‖^2| ≤ 2* |t| * ‖v‖^2 := by
    have h1 : |b*(1-L)+t*‖v‖^2| ≤ |b*(1-L)| + |t*‖v‖^2| := by
      simpa only [sub_neg_eq_add,abs_neg] using abs_sub (b*(1-L)) (-(t*‖v‖^2))
    rw [abs_mul,abs_mul,show |1-L| = |L-1| by rw [abs_sub_comm],
      abs_of_nonneg (sq_nonneg ‖v‖)] at h1
    have H := mul_le_mul hb hdist (abs_nonneg _) (norm_nonneg v)
    nlinarith
  have hsmall : |t| * C<ε := (lt_div_iff₀ hC).1 htδ
  apply (div_le_iff₀ hden).2
  dsimp [C] at hsmall
  have hc : 0≤ε*L := mul_nonneg hε.le hL
  linarith [abs_nonneg t]

#print axioms reverse_ray_lower
#print axioms Data.top_eigen_not_singleton
#print axioms Data.spectral_iff
#print axioms Data.val_convex
#print axioms Data.val_convex_subdiff
#print axioms hilbert_uniformGateaux
end JTZ
