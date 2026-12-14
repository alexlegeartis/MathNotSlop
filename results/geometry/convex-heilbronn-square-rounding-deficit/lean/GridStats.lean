import GridCoordinates
namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem diamond_sample_stats (n : ℕ) (Δ : ℝ) (hΔ : 0<Δ) (h : (n:ℝ)*Δ=4) :
    |∑ i∈Finset.range n,dx ((i:ℝ)*Δ)|≤Δ ∧ |∑ i∈Finset.range n,dy ((i:ℝ)*Δ)|≤Δ ∧
    |(∑ i∈Finset.range n,|dx ((i:ℝ)*Δ)|)-(n:ℝ)/2|≤Δ ∧
    |(∑ i∈Finset.range n,|dy ((i:ℝ)*Δ)|)-(n:ℝ)/2|≤Δ := by
  obtain ⟨hx,hy,hax,hay⟩ := diamond_quad_error n Δ hΔ h
  have end_x : dx ((n:ℝ)*Δ)=dx 0 := by rw [h]; norm_num [dx,ramp,max_def]
  have end_y : dy ((n:ℝ)*Δ)=dy 0 := by rw [h]; norm_num [dy,ramp,max_def]
  have end_ax : ax ((n:ℝ)*Δ)=ax 0 := by rw [h]; norm_num [ax,ramp,max_def]
  have end_ay : ay ((n:ℝ)*Δ)=ay 0 := by rw [h]; norm_num [ay,ramp,max_def]
  have Q (f : ℝ→ℝ) (hf : f ((n:ℝ)*Δ)=f 0) :
    quad n Δ f = Δ * ∑ i∈Finset.range n,f ((i:ℝ)*Δ) := trap_eq_sample f n Δ hf
  rw [Q dx end_x,abs_mul,abs_of_pos hΔ,pow_two] at hx
  rw [Q dy end_y,abs_mul,abs_of_pos hΔ,pow_two] at hy
  rw [Q ax end_ax] at hax
  rw [Q ay end_ay] at hay
  have Eq (f : ℝ→ℝ) : Δ*(∑ i∈Finset.range n,f ((i:ℝ)*Δ))-2 =
    Δ*((∑ i∈Finset.range n,f ((i:ℝ)*Δ))-(n:ℝ)/2) := by
    linarith only [show Δ*((n:ℝ)/2)=2 by linarith only [h,mul_comm Δ (n:ℝ)],
      show Δ*((∑ i∈Finset.range n,f ((i:ℝ)*Δ))-(n:ℝ)/2)=
        Δ*(∑ i∈Finset.range n,f ((i:ℝ)*Δ))-Δ*((n:ℝ)/2) by ring]
  rw [Eq,abs_mul,abs_of_pos hΔ,pow_two] at hax
  rw [Eq,abs_mul,abs_of_pos hΔ,pow_two] at hay
  have haxi : ∀ i∈Finset.range n, ax ((i:ℝ)*Δ)=|dx ((i:ℝ)*Δ)| :=
    fun i _ => (abs_dx ((i:ℝ)*Δ)).symm
  have hayi : ∀ i∈Finset.range n, ay ((i:ℝ)*Δ)=|dy ((i:ℝ)*Δ)| := by
    intro i hi
    have hi₁ : (i:ℝ)≤(n:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
    have H := mul_le_mul_of_nonneg_right hi₁ hΔ.le
    exact (abs_dy _ (by positivity) (H.trans h.le)).symm
  rw [Finset.sum_congr rfl haxi] at hax
  rw [Finset.sum_congr rfl hayi] at hay
  exact ⟨le_of_mul_le_mul_left hx hΔ,le_of_mul_le_mul_left hy hΔ,
    le_of_mul_le_mul_left hax hΔ,le_of_mul_le_mul_left hay hΔ⟩

#print axioms diamond_sample_stats
end OSP.HeilbronnRounding
