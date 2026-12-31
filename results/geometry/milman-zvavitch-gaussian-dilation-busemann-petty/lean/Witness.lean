import Bump

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section

def signed {a b c:ℝ} (N:ℕ) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3) (z:ℝ) : ℝ :=
  coefA N*β1.f z-β2.f z+coefC N*β3.f z

theorem signed_smooth {a b c:ℝ} (N:ℕ) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3) :
    ContDiff ℝ ∞ (signed N β1 β2 β3) := by
  unfold signed
  exact ((contDiff_const.mul β1.smooth).sub β2.smooth).add (contDiff_const.mul β3.smooth)

theorem signed_compact {a b c:ℝ} (N:ℕ) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3) :
    HasCompactSupport (signed N β1 β2 β3) := by
  unfold signed
  exact ((β1.compact.mul_left (f:=fun _=>coefA N)).sub β2.compact).add (β3.compact.mul_left (f:=fun _=>coefC N))

theorem signed_integral {a b c:ℝ} {N:ℕ} (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3)
    {g:ℝ→ℝ} (hg:Continuous g) :
    (∫ z,signed N β1 β2 β3 z*g z)=coefA N*β1.avg g-β2.avg g+coefC N*β3.avg g := by
  have he:(fun z=>signed N β1 β2 β3 z*g z)=
      (fun z=>coefA N*(β1.f z*g z)-β2.f z*g z+coefC N*(β3.f z*g z)):=by
    funext z; unfold signed; ring
  rw [he]
  let f1:ℝ→ℝ:=fun z=>coefA N*(β1.f z*g z)
  let f2:ℝ→ℝ:=fun z=>β2.f z*g z
  let f3:ℝ→ℝ:=fun z=>coefC N*(β3.f z*g z)
  have i1:Integrable f1:=(β1.integ hg).const_mul _
  have i2:Integrable f2:=β2.integ hg
  have i3:Integrable f3:=(β3.integ hg).const_mul _
  change (∫ z, (f1-f2+f3) z)=_
  rw [integral_add' (i1.sub i2) i3,integral_sub' i1 i2]
  dsimp only [f1,f2,f3,Bump.avg]
  rw [integral_const_mul,integral_const_mul]


theorem signed_positive {a b c:ℝ} {N:ℕ} (hN:0<N) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3)
    {z:ℝ} (h:0<signed N β1 β2 β3 z) : β1.f z≠0 ∨ β3.f z≠0 := by
  by_contra hn
  push_neg at hn
  unfold signed at h
  rw [hn.1,hn.2] at h
  linarith [β2.nonneg z]

theorem signed_negative {a b c:ℝ} {N:ℕ} (hN:0<N) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3)
    {z:ℝ} (h:signed N β1 β2 β3 z<0) : β2.f z≠0 := by
  intro hn
  unfold signed at h
  rw [hn] at h
  linarith [mul_nonneg (A_pos hN).le (β1.nonneg z),mul_nonneg (C_pos hN).le (β3.nonneg z)]

theorem signed_zero_out {a b c:ℝ} (N:ℕ) (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3)
    (ha:0<a) (hb:b<1) (hc:0<c) (z:ℝ) (hz:z≤0∨1≤z) :
    signed N β1 β2 β3 z=0 := by
  have h1:β1.f z=0:=by
    by_contra hn
    obtain ⟨hl,hr⟩:=β1.support z hn
    rcases hz with hh | hh
    · linarith
    · linarith [z12,z23,z3lt]
  have h2:β2.f z=0:=by
    by_contra hn
    obtain ⟨hl,hr⟩:=β2.support z hn
    rcases hz with hh | hh
    · linarith [z2pos]
    · linarith
  have h3:β3.f z=0:=by
    by_contra hn
    obtain ⟨hl,hr⟩:=β3.support z hn
    rcases hz with hh | hh
    · linarith
    · linarith [z3lt]
  simp [signed,h1,h2,h3]

theorem ker_cont (N:ℕ) (s:ℝ) : Continuous (fun z:ℝ=>ker N s (z^2)) := by
  unfold ker
  exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun z:ℝ=>s-z^2))).pow _

/-- All signed kernels increase under the one-sided smoothing:
positive mass moves left and negative mass moves right. -/
theorem signed_kernel {a b c:ℝ} {N:ℕ} (hN:0<N)
    (β1:Bump a z1) (β2:Bump z2 b) (β3:Bump c z3) (ha:0<a) (hc:0<c)
    {s:ℝ} (hs:s≤1) :
    0≤∫ z,signed N β1 β2 β3 z*ker N s (z^2) := by
  rw [signed_integral β1 β2 β3 (ker_cont N s)]
  have h1:ker N s (1/4)≤β1.avg (fun z=>ker N s (z^2)):=by
    apply β1.le_avg (ker_cont N s)
    intro z hz
    obtain ⟨hl,hr⟩:=β1.support z hz
    apply ker_anti
    rw [←z1sq]
    exact pow_le_pow_left₀ (by linarith) hr.le _
  have h2:β2.avg (fun z=>ker N s (z^2))≤ker N s (1/2):=by
    apply β2.avg_le (ker_cont N s)
    intro z hz
    obtain ⟨hl,hr⟩:=β2.support z hz
    apply ker_anti
    rw [←z2sq]
    exact pow_le_pow_left₀ z2pos.le hl.le _
  have h3:ker N s (3/4)≤β3.avg (fun z=>ker N s (z^2)):=by
    apply β3.le_avg (ker_cont N s)
    intro z hz
    obtain ⟨hl,hr⟩:=β3.support z hz
    apply ker_anti
    rw [←z3sq]
    exact pow_le_pow_left₀ (by linarith) hr.le _
  have hg:=G_nonneg hN hs
  unfold G at hg
  linarith [mul_le_mul_of_nonneg_left h1 (A_pos hN).le,mul_le_mul_of_nonneg_left h3 (C_pos hN).le]

/-- Concrete scalar witness, with a uniform strict separation margin on
the actual sign supports, and a strictly negative volume derivative. -/
structure SoftWitness (N:ℕ) where
  w0 : ℝ→ℝ
  smooth : ContDiff ℝ ∞ w0
  compact : HasCompactSupport w0
  zero_out : ∀ z, z≤0 ∨ 1≤z → w0 z=0
  equator : ∀ s≤1, 0≤∫ z,w0 z*ker N s (z^2)
  gap : (∫ z,w0 z*H N z)<0
  margin : ℝ
  margin_pos : 0<margin
  pos_low : ∀ z : ℝ, 0 < w0 z → MZ.rho0 z < MZ.threshold - margin
  neg_high : ∀ z : ℝ, w0 z < 0 → MZ.threshold + margin < MZ.rho0 z

theorem softWitness_exists {N:ℕ} (hN:0<N) : Nonempty (SoftWitness N) := by
  let A:=coefA N
  let C:=coefC N
  have hA:0<A:=A_pos hN
  have hC:0<C:=C_pos hN
  let g:= -(A*H N z1-H N z2+C*H N z3)
  have hg:0<g:=neg_pos.mpr (atom_gap hN)
  let η:=g/(2*(A+1+C))
  have hη:0<η:=div_pos hg (by positivity)
  have hηg:(A+1+C)*η=g/2:=by
    dsimp [η]
    have hn:0<A+1+C:=by positivity
    field_simp [hn.ne']
  let d:=min (threshold-rho0 z1) (rho0 z2-threshold)/2
  have hd:0<d:=div_pos (lt_min (sub_pos.mpr rho1_lt) (sub_pos.mpr rho2_gt)) (by norm_num)
  have hd1:d<threshold-rho0 z1:=by
    have hh:=min_le_left (threshold-rho0 z1) (rho0 z2-threshold)
    dsimp [d]; linarith [rho1_lt]
  have hd2:d<rho0 z2-threshold:=by
    have hh:=min_le_right (threshold-rho0 z1) (rho0 z2-threshold)
    dsimp [d]; linarith [rho2_gt]
  have hd3:d<threshold-rho0 z3:=by rw [rho3,←rho1]; exact hd1
  let U1: Set ℝ:={z| |H N z-H N z1|<η ∧ rho0 z<threshold-d}
  let U2: Set ℝ:={z| |H N z-H N z2|<η ∧ threshold+d<rho0 z}
  let U3: Set ℝ:={z| |H N z-H N z3|<η ∧ rho0 z<threshold-d}
  have o1:IsOpen U1:= (isOpen_lt ((H_cont N).sub continuous_const).abs continuous_const).inter (isOpen_lt rho0_cont continuous_const)
  have o2:IsOpen U2:= (isOpen_lt ((H_cont N).sub continuous_const).abs continuous_const).inter (isOpen_lt continuous_const rho0_cont)
  have o3:IsOpen U3:= (isOpen_lt ((H_cont N).sub continuous_const).abs continuous_const).inter (isOpen_lt rho0_cont continuous_const)
  have p1:z1∈U1:=by dsimp [U1]; exact ⟨by simpa using hη,by linarith⟩
  have p2:z2∈U2:=by dsimp [U2]; exact ⟨by simpa using hη,by linarith⟩
  have p3:z3∈U3:=by dsimp [U3]; exact ⟨by simpa using hη,by linarith⟩
  obtain ⟨a,ha,ha',β1,h1⟩:=left_bump z1pos o1 p1
  obtain ⟨b,hb',hb,β2,h2⟩:=right_bump (z23.trans z3lt) o2 p2
  obtain ⟨c,hc,hc',β3,h3⟩:=left_bump z3pos o3 p3
  refine ⟨⟨signed N β1 β2 β3,signed_smooth ..,signed_compact ..,signed_zero_out N β1 β2 β3 ha hb hc,?_,?_,d,hd,?_,?_⟩⟩
  · intro s hs
    exact signed_kernel hN β1 β2 β3 ha hc hs
  · rw [signed_integral β1 β2 β3 (H_cont N)]
    have e1:β1.avg (H N)≤H N z1+η:=by
      apply β1.avg_le (H_cont N)
      intro z hz
      have hh:|H N z-H N z1|<η:=(h1 z hz).1
      linarith [(abs_lt.mp hh).2]
    have e2:H N z2-η≤β2.avg (H N):=by
      apply β2.le_avg (H_cont N)
      intro z hz
      have hh:|H N z-H N z2|<η:=(h2 z hz).1
      linarith [(abs_lt.mp hh).1]
    have e3:β3.avg (H N)≤H N z3+η:=by
      apply β3.avg_le (H_cont N)
      intro z hz
      have hh:|H N z-H N z3|<η:=(h3 z hz).1
      linarith [(abs_lt.mp hh).2]
    change A*β1.avg (H N)-β2.avg (H N)+C*β3.avg (H N)<0
    have hh1:=mul_le_mul_of_nonneg_left e1 hA.le
    have hh3:=mul_le_mul_of_nonneg_left e3 hC.le
    have hbound:A*β1.avg (H N)-β2.avg (H N)+C*β3.avg (H N)≤
      A*H N z1-H N z2+C*H N z3+(A+1+C)*η:=by linarith
    rw [hηg] at hbound
    change 0< -(A*H N z1-H N z2+C*H N z3) at hg
    change A*β1.avg (H N)-β2.avg (H N)+C*β3.avg (H N)≤A*H N z1-H N z2+C*H N z3+ (-(A*H N z1-H N z2+C*H N z3))/2 at hbound
    linarith
  · intro z hz
    rcases signed_positive hN β1 β2 β3 hz with hz1 | hz3
    · exact (h1 z hz1).2
    · exact (h3 z hz3).2
  · intro z hz
    exact (h2 z (signed_negative hN β1 β2 β3 hz)).2

end
end MZ
