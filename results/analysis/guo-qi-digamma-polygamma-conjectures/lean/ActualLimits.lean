import Actual
import Limits
namespace GuoQi
open Set Filter
open scoped Topology
lemma sqrt_shift_zero : Tendsto (fun x : ℝ => Real.sqrt (x+1)) (𝓝[>] (-1)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : ContinuousAt (fun x : ℝ => Real.sqrt (x+1)) (-1) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s:=Ioi (-1))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.mpr (by linarith [show -1 < x from hx])

lemma actualG_left (dg : DigammaInput) (i : ℕ) (hi : 1 ≤ i) :
    Tendsto (actualG i) (𝓝[>] (-1)) (if Odd i then atTop else atBot) := by
  have h := (G_zero (j:=i+1) (by omega)).comp sqrt_shift_zero
  have he : (fun x : ℝ => coeff i * G (i+1) (Real.sqrt (x+1))) =ᶠ[𝓝[>] (-1)] actualG i := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (actualG_eq dg i hi hx).symm
  split_ifs with ho
  · exact (h.const_mul_atTop (show 0 < coeff i by rw [coeff_odd ho]; positivity)).congr' he
  · have hh : Even i := Nat.not_odd_iff_even.mp ho
    exact (h.const_mul_atTop_of_neg (show coeff i < 0 by rw [coeff_even hh]; simp <;> positivity)).congr' he

lemma actualG_right (dg : DigammaInput) (i : ℕ) (hi : 1 ≤ i)
    (asy : ∀ p : ℕ, 1 < p → Tendsto (fun u:ℝ => u^(p-1)*S p u) atTop
      (𝓝 ((p-1:ℕ):ℝ)⁻¹)) :
    Tendsto (actualG i) atTop (𝓝 (if i=1 then 1 else 0)) := by
  have ht : Tendsto (fun x : ℝ => Real.sqrt (x+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h := ((G_atTop asy (j:=i+1) (by omega)).comp ht).const_mul (coeff i)
  have he : coeff i * (if i+1=2 then (1:ℝ) else 0) = (if i=1 then 1 else 0) := by
    by_cases h1 : i=1
    · subst i; norm_num [coeff]
    · simp [h1,show i+1 ≠ 2 by omega]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (-1:ℝ)] with x hx
  exact (actualG_eq dg i hi hx).symm
end GuoQi
