import Base

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weak_quad_limit_le (T : H→L[ℝ] H) (hT : T.IsSymmetric)
    (hp : ∀ x,0≤quad T x) {u : ℕ→H} {x : H} (hu : WeakTends u x)
    {a : ℝ} (ha : Tendsto (fun n => quad T (u n)) atTop (𝓝 a)) :
    quad T x≤a := by
  by_contra! h
  let e := (quad T x-a)/3
  have he : 0 < e := by dsimp [e]; linarith
  have hL := weak_quad_lower T hT hp hu e he
  have hU := (tendsto_order.1 ha).2 (a+e) (by linarith)
  obtain ⟨n,hnL,hnU⟩ := (hL.and hU).exists
  dsimp [e] at *
  linarith

/-- Bounded sequences whose positive injective quadratic form tends to zero
are weakly null. This proves the weak cluster-point step using only the
generic weak sequential compactness fact. -/
theorem weak_null_of_quad
    (wc : WeakCompactness H)
    (T : H→L[ℝ] H) (hs : T.IsSymmetric) (hp : ∀ x,0≤quad T x)
    (hi : ∀ x, T x=0 → x=0) {u : ℕ→H} {C : ℝ}
    (hbd : ∀ n, ‖u n‖≤C)
    (hq : Tendsto (fun n => quad T (u n)) atTop (𝓝 0)) :
    WeakTends u 0 := by
  intro v
  rw [inner_zero_right,Metric.tendsto_atTop']
  by_contra! hn
  obtain ⟨ε,hε,hbad⟩ := hn
  obtain ⟨φ,hφ,hφbad⟩ := Nat.exists_strictMono_subsequence hbad
  obtain ⟨ψ,x,hψ,hx⟩ := wc (u∘φ) C (fun n => hbd (φ n))
  have hvar : Tendsto (fun n => quad T ((u∘φ∘ψ) n)) atTop (𝓝 0) :=
    hq.comp (hφ.comp hψ).tendsto_atTop
  have hxweak : WeakTends (u∘φ∘ψ) x := hx
  have hle := weak_quad_limit_le T hs hp hxweak hvar
  have hx0 : x=0 := hi x (quad_eq_zero_imp T hs hp (le_antisymm hle (hp x)))
  have ht := hxweak v
  rw [hx0,inner_zero_right,Metric.tendsto_atTop'] at ht
  obtain ⟨N,hN⟩ := ht ε hε
  exact (not_lt_of_ge (hφbad (ψ (N+1)))) (hN (N+1) (by omega))

namespace Data
variable (d : Data H)

theorem approx_units_weak_null (wc : WeakCompactness H) (hne : d.NoTopEigen) :
    ∃ u : ℕ→H, (∀ n, ‖u n‖=1) ∧ Tendsto (fun n => quad d.A (u n)) atTop (𝓝 d.M) ∧
      WeakTends u 0 := by
  obtain ⟨u,hn,hQ⟩ := d.exists_unit_sequence
  refine ⟨u,hn,hQ,?_⟩
  have h0 : Tendsto (fun n => 1-quad d.A (u n)/d.M) atTop (𝓝 (1-d.M/d.M)) :=
    tendsto_const_nhds.sub (hQ.div_const d.M)
  rw [div_self d.Mpos.ne',sub_self] at h0
  have hB : Tendsto (fun n => quad d.B (u n)) atTop (𝓝 0) := by
    refine h0.congr fun n => ?_
    rw [d.quad_B,q,hn n,one_pow]
  exact weak_null_of_quad wc d.B d.B_symm d.B_nonneg
    (fun x hx=>hne x ((d.B_zero_iff x).mp hx)) (fun n=>(hn n).le) hB

/-- For every point of the solid ellipsoid, construct an actual boundary
sequence with the precise weak and norm-square recovery limits. General M
is handled directly; the normalized formula in the note is M=1. -/
theorem recovery_sequence (wc : WeakCompactness H) (hne : d.NoTopEigen)
    {x : H} (hx : x∈d.K) :
    ∃ s : ℕ→H, (∀ n,s n∈d.S) ∧ WeakTends s x ∧
      Tendsto (fun n => q (s n)) atTop (𝓝 (d.F x)) := by
  obtain ⟨u,hn,hQ,hWeak⟩ := d.approx_units_weak_null wc hne
  let P : ℕ→ℝ := fun n => quad d.A (u n)
  let C : ℕ→ℝ := fun n => ⟪d.A x,u n⟫
  let D : ℝ := 1-quad d.A x
  have hD : 0≤D := sub_nonneg.mpr (show quad d.A x≤1 from hx)
  have hP : ∀ n, 0 < P n := fun n => by
    have H := d.lower (u n)
    rw [q,hn n,one_pow,mul_one] at H
    exact d.cpos.trans_le H
  have hClim : Tendsto C atTop (𝓝 0) := by simpa [C] using hWeak (d.A x)
  have hPlim : Tendsto P atTop (𝓝 d.M) := hQ
  let V : ℕ→ℝ := fun n => (C n)^2+P n*D
  have hV : ∀ n,0≤V n := fun n => add_nonneg (sq_nonneg _) (mul_nonneg (hP n).le hD)
  have hVlim : Tendsto V atTop (𝓝 (d.M*D)) := by
    simpa [V] using ((hClim.pow 2).add (hPlim.mul_const D))
  let t : ℕ→ℝ := fun n => (Real.sqrt (V n)-C n)/P n
  let r : ℝ := Real.sqrt (d.M*D)/d.M
  have htlim : Tendsto t atTop (𝓝 r) := by
    have H := (Real.continuous_sqrt.continuousAt.tendsto.comp hVlim).sub hClim
    simpa [t,r,Pi.div_def] using H.div hPlim d.Mpos.ne'
  have ht2 : ∀ n,P n*(t n)^2+2*C n*t n=D := by
    intro n
    have hs := Real.sq_sqrt (hV n)
    dsimp [V] at hs
    dsimp [t]
    field_simp [ne_of_gt (hP n)]
    nlinarith
  let s : ℕ→H := fun n => x+t n • u n
  have hs : ∀ n,s n∈d.S := by
    intro n
    change quad d.A (x+t n • u n)=1
    rw [quad_add_smul d.A d.symm]
    have H := ht2 n
    dsimp [P,C,D] at H
    linarith
  have hsWeak : WeakTends s x := by
    intro v
    have hv : Tendsto (fun n => ⟪v,u n⟫) atTop (𝓝 0) := by simpa using hWeak v
    have hc : Tendsto (fun _ : ℕ => ⟪v,x⟫) atTop (𝓝 ⟪v,x⟫) := tendsto_const_nhds
    have H := hc.add (htlim.mul hv)
    simpa [s,inner_add_right,real_inner_smul_right] using H
  have hr2 : r^2=D/d.M := by
    have hs := Real.sq_sqrt (mul_nonneg d.Mpos.le hD)
    dsimp [r]
    field_simp [d.Mpos.ne']
    nlinarith
  have hv : Tendsto (fun n => ⟪x,u n⟫) atTop (𝓝 0) := by simpa using hWeak x
  have hsNorm : ∀ n,q (s n)=q x+2*t n*⟪x,u n⟫+(t n)^2 := by
    intro n
    dsimp [s,q]
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hn n,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have hsLim : Tendsto (fun n => q x+2*t n*⟪x,u n⟫+(t n)^2) atTop (𝓝 (q x+r^2)) := by
    simpa using ((tendsto_const_nhds.add ((htlim.const_mul 2).mul hv)).add (htlim.pow 2))
  refine ⟨s,hs,hsWeak,?_⟩
  rw [hr2,show q x+D/d.M=d.F x by dsimp [D]; rw [d.F_formula]] at hsLim
  exact hsLim.congr (fun n => (hsNorm n).symm)

/-- In particular, zero is the weak limit of boundary points, while
zero is not on the boundary. This also witnesses failure of weak closedness. -/
theorem weak_recovery_zero (wc : WeakCompactness H) (hne : d.NoTopEigen) :
    ∃ s : ℕ→H, (∀ n,s n∈d.S) ∧ WeakTends s 0 ∧ (0:H)∉d.S := by
  obtain ⟨s,hs,hw,_⟩ := d.recovery_sequence wc hne d.zero_mem_K
  exact ⟨s,hs,hw,d.zero_not_S⟩

end Data
#print axioms weak_quad_limit_le
#print axioms weak_null_of_quad
#print axioms Data.approx_units_weak_null
#print axioms Data.recovery_sequence
#print axioms Data.weak_recovery_zero
end JTZ
