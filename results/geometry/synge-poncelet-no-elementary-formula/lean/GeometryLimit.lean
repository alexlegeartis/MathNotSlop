import Dynamics
namespace Synge
open Filter Topology
noncomputable section
lemma disk_inside {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2)
    (x y : ℝ) (hd : (x-uu u)^2+y^2≤(rr u)^2) :
    2*Real.sin u^2-1≤x ∧ Real.sin u*x+Real.cos u*y≤Real.sin u ∧
      Real.sin u*x-Real.cos u*y≤Real.sin u := by
  let s := Real.sin u
  let c := Real.cos u
  have hs : 0<s ∧ s<1 := sin_bounds hu hu'
  have hr : 0<rr u := by unfold rr; exact mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)
  have he : s-s*uu u=rr u := by unfold s uu rr; ring
  have hunit : s^2+c^2=1 := Real.sin_sq_add_cos_sq u
  have hh : x≥uu u-rr u := by nlinarith [sq_nonneg y]
  refine ⟨?_,side_bound hunit hr he hd,?_⟩
  · have hL : uu u-rr u=2*s^2-1 := by unfold s uu rr; ring
    rwa [← hL]
  · have h := side_bound (s:=s) (c:=c) (y:=-y) hunit hr he (by simpa using hd)
    simpa [sub_eq_add_neg,mul_neg] using h
lemma contact_on_sides {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) (i : Fin 3) :
    let p := normContact u i
    (p.1-uu u)^2+p.2^2=(rr u)^2 ∧
    (if i=0 then p.1=2*Real.sin u^2-1
     else if i=1 then Real.sin u*p.1+Real.cos u*p.2=Real.sin u
     else Real.sin u*p.1-Real.cos u*p.2=Real.sin u) := by
  have hunit := Real.sin_sq_add_cos_sq u
  have hc := contact_scalar (s:=Real.sin u) (c:=Real.cos u) (u:=uu u) (r:=rr u)
    hunit rfl rfl
  fin_cases i <;> simp [normContact]
  · exact hc.1
  · exact ⟨by simpa using hc.2.2.2.1,hc.2.2.1⟩
  · constructor
    · simpa using hc.2.2.2.1
    · simpa [sub_eq_add_neg,mul_neg,neg_neg] using hc.2.2.1
lemma contacts_in_triangle {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) (i : Fin 3) :
    let p := normContact u i
    2*Real.sin u^2-1≤p.1 ∧ Real.sin u*p.1+Real.cos u*p.2≤Real.sin u ∧
      Real.sin u*p.1-Real.cos u*p.2≤Real.sin u := by
  exact disk_inside hu hu' _ _ (contact_on_sides hu hu' i).1.le
lemma vertex_bounds (u : ℝ) (i : Fin 3) :
    |(normVertex u i).1|≤1 ∧ |(normVertex u i).2|≤1 := by
  have hc : |Real.cos (2*u)|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hs : |Real.sin (2*u)|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  fin_cases i <;> simp [normVertex,hc,hs]
lemma horizontal_offset_tendsto {z : ℝ} (hz : Good z) (i : Fin 3) :
    Tendsto (fun n => (-1:ℝ)^n*rad z n*(normVertex (ph z n) i).1) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) (rad_tendsto hz)
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,abs_neg,abs_one,one_pow,one_mul,
    Real.norm_eq_abs,abs_of_pos (rad_pos hz n),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (rad_pos hz n).le (vertex_bounds (ph z n) i).1
lemma vertical_offset_tendsto {z : ℝ} (hz : Good z) (i : Fin 3) :
    Tendsto (fun n => rad z n*(normVertex (ph z n) i).2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (rad_tendsto hz)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (rad_pos hz n),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (rad_pos hz n).le (vertex_bounds (ph z n) i).2
theorem vertex_tendsto {z : ℝ} (hz : Good z) (i : Fin 3) :
    Tendsto (fun n => vertex z n i) atTop (𝓝 (lim z,0)) := by
  have hh := (ctr_tendsto hz).add (horizontal_offset_tendsto hz i)
  have hv := vertical_offset_tendsto hz i
  simpa only [add_zero,vertex,transform] using hh.prodMk_nhds hv
end
end Synge
