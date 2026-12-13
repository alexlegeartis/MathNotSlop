import Differential
open Set
namespace Alexander

noncomputable def envelope (a b e L x : ℝ) :=
  8*Real.arcsin (a*x)-2*Real.arcsin (b*x)-8*Real.arcsin (e*x)-L*x
noncomputable def envD (a b e L x : ℝ) :=
  8*(a/rad a x)-2*(b/rad b x)-8*(e/rad e x)-L
noncomputable def envDD (a b e x : ℝ) :=
  8*(a^3*x/(rad a x)^3)-2*(b^3*x/(rad b x)^3)-8*(e^3*x/(rad e x)^3)
noncomputable def shape (a b e x : ℝ) :=
  b^3*(ratio a b x)^3 + 4*e^3*(ratio a e x)^3

theorem env_first {a b e L x : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : e ∈ Ico 0 1)
    (hx : x ∈ Icc 0 1) : HasDerivAt (envelope a b e L) (envD a b e L x) x := by
  convert! ((((asinD1 ha.1 ha.2 hx).const_mul 8).sub
    ((asinD1 hb.1 hb.2 hx).const_mul 2)).sub
    ((asinD1 he.1 he.2 hx).const_mul 8)).sub ((hasDerivAt_id x).const_mul L) using 1
  simp [envD]

theorem env_second {a b e L x : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : e ∈ Ico 0 1)
    (hx : x ∈ Icc 0 1) : HasDerivAt (envD a b e L) (envDD a b e x) x := by
  convert! ((((asinD2 ha.1 ha.2 hx).const_mul 8).sub
    ((asinD2 hb.1 hb.2 hx).const_mul 2)).sub
    ((asinD2 he.1 he.2 hx).const_mul 8)).sub (hasDerivAt_const x L) using 1
  simp [envDD]

theorem shape_mono {a b e : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : e ∈ Ico 0 1)
    (hea : e ≤ a) (hab : a ≤ b) (hd : 4*e^3*(a^2-e^2) ≤ b^3*(b^2-a^2)) :
    MonotoneOn (shape a b e) (Icc 0 1) := by
  let G := fun x => 3*x*rad a x*(b^3*(b^2-a^2)/(rad b x)^5 -
        4*e^3*(a^2-e^2)/(rad e x)^5)
  have hD (x : ℝ) (hx : x∈Icc 0 1) : HasDerivAt (shape a b e) (G x) x := by
    have H := ((ratio_cube_deriv ha.1 ha.2 hb.1 hb.2 hx).const_mul (b^3)).add
      ((ratio_cube_deriv ha.1 ha.2 he.1 he.2 hx).const_mul (4*e^3))
    convert! H using 1
    dsimp [G]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx'
  have hx : x∈Icc (0:ℝ) 1 := interior_subset hx'
  rw [(hD x hx).deriv]
  dsimp [G]
  refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1) (rad_pos ha.1 ha.2 hx).le) ?_
  apply sub_nonneg.2
  have hrbe : rad b x ≤ rad e x := by
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_right (hea.trans hab) hx.1
    exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg he.1 hx.1) h 2) _
  have hpb := pow_pos (rad_pos hb.1 hb.2 hx) 5
  have hpe := pow_pos (rad_pos he.1 he.2 hx) 5
  have hle := pow_le_pow_left₀ (rad_pos hb.1 hb.2 hx).le hrbe 5
  have hn : 0 ≤ 4*e^3*(a^2-e^2) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg he.1 3)) (sub_nonneg.2 (pow_le_pow_left₀ he.1 hea 2))
  exact (div_le_div_of_nonneg_left hn hpb hle).trans (div_le_div_of_nonneg_right hd hpb.le)

theorem normalized_envDD {a b e x : ℝ}
    (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : e ∈ Ico 0 1)
    (hx : x ∈ Icc 0 1) :
    envDD a b e x = (2*x/(rad a x)^3)*(4*a^3-shape a b e x) := by
  unfold envDD shape ratio
  field_simp [(rad_pos ha.1 ha.2 hx).ne', (rad_pos hb.1 hb.2 hx).ne',
    (rad_pos he.1 he.2 hx).ne']
    <;> ring

theorem env_turn {a b e L : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : e ∈ Ico 0 1)
    (hea : e ≤ a) (hab : a ≤ b) (hd : 4*e^3*(a^2-e^2) ≤ b^3*(b^2-a^2))
    (h1 : envelope a b e L 1 = 0)
    {r x : ℝ} (hr : 0 ≤ r) (hrx : r ≤ x) (hx : x ≤ 1) (hrv : 0 ≤ envelope a b e L r)
    (hr0 : r=0 → 0 ≤ envD a b e L 0) : 0 ≤ envelope a b e L x := by
  refine one_turn (fun _ hx => env_first ha hb he hx) (fun _ hx => env_second ha hb he hx) ?_
    (by simp [envelope]) h1 hr hrx hx hrv hr0
  intro u v hu huv hv hvpos
  have hu' : u∈Icc (0:ℝ) 1 := ⟨hu,huv.trans hv⟩
  have hv' : v∈Icc (0:ℝ) 1 := ⟨hu.trans huv,hv⟩
  by_cases hv0 : v=0
  · have hu0 : u=0 := by linarith
    simp [envDD,hu0]
  have hvp : 0<v := lt_of_le_of_ne hv'.1 (Ne.symm hv0)
  rw [normalized_envDD ha hb he hu', normalized_envDD ha hb he hv'] at *
  have hf : 0 < 2*v/(rad a v)^3 := div_pos (by positivity) (pow_pos (rad_pos ha.1 ha.2 hv') _)
  have hh : 0 ≤ 4*a^3-shape a b e v := by
    exact nonneg_of_mul_nonneg_right hvpos hf
  have hm := shape_mono ha hb he hea hab hd hu' hv' huv
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hu) (pow_nonneg (rad_pos ha.1 ha.2 hu').le 3)) (by linarith)

#print axioms env_turn
end Alexander
