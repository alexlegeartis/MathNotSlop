import ComplexOrbit
import WithinRing
namespace OSP.Erdos660
open scoped BigOperators
noncomputable def withinC (m : ℕ) (R z : ℝ) : Finset ℂ := by
  classical
  exact (lowerArcList m (2-2*z*z) (2*(R*R))).image (fun x : ℝ => (x:ℂ))

theorem withinC_size (m : ℕ) (R z : ℝ) (hm : 0<m) (hR : 0<R) :
    (withinC m R z).card=m/2 := by
  classical
  unfold withinC
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective,lowerArcList_card _ _ _ hm]
  positivity

theorem withinC_trace_subset (m : ℕ) (R z : ℝ) (hm : 3≤m) :
    letI := Classical.decEq ℂ
    withinC m R z ⊆ (powerOrbit (ringRoot m) m).image
      (phaseTrace (2-2*z*z) (R*R) (cis 0)) := by
  classical
  intro v hv
  obtain ⟨r, hr, hvr⟩ := Finset.mem_image.mp hv
  obtain ⟨j,hj,hjr⟩ := Finset.mem_image.mp hr
  have Hj := Finset.mem_range.mp hj
  refine Finset.mem_image.mpr ⟨ringRoot m^(j+1),?_,?_⟩
  · exact Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr (by omega),rfl⟩
  · rw [root_pow,phaseTrace_cis,zero_add]
    rw [←hvr,←hjr]
    push_cast
    ring

theorem withinC_actual_subset (m : ℕ) (R z θ : ℝ) (hm : 3≤m)
    (hrz : R^2+z^2=1) (D : Finset ℂ)
    (H : ∀ i<m, ∀ j<m, i≠j →
      let α := θ+2*Real.pi*(i:ℝ)/m
      let β := θ+2*Real.pi*(j:ℝ)/m
      (((R*Real.cos α-R*Real.cos β)^2+(R*Real.sin α-R*Real.sin β)^2:ℝ):ℂ)∈D) :
    withinC m R z ⊆ D := by
  classical
  intro v hv
  obtain ⟨r, hrr, hvr⟩ := Finset.mem_image.mp hv
  obtain ⟨j,hj,hjr⟩ := Finset.mem_image.mp hrr
  have Hj := Finset.mem_range.mp hj
  have hh := H (j+1) (by omega) 0 (by omega) (by omega)
  have he := squared_latitude_distance (θ+2*Real.pi*((j+1:ℕ):ℝ)/m)
    (θ+2*Real.pi*((0:ℕ):ℝ)/m) R R z z hrz hrz
  have hphase : θ+2*Real.pi*((j+1:ℕ):ℝ)/m-(θ+2*Real.pi*((0:ℕ):ℝ)/m)
      = 2*Real.pi*((j:ℝ)+1)/m := by push_cast; ring
  rw [hphase,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero] at he
  dsimp only at hh
  rw [he] at hh
  rw [←hvr,←hjr]
  exact hh

theorem orbit_torsion {N : ℕ} (hN : 0<N) :
    ∀ x∈powerOrbit (ringRoot N) N, torsion x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨N,hN,?_⟩
  rw [←pow_mul,Nat.mul_comm,pow_mul,root_period _ hN.ne',one_pow]

theorem gcd_orders (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    let d := u.gcd v
    let a := u/d
    let b := v/d
    0<d ∧ 0<a ∧ 0<b ∧ a.Coprime b ∧ d*a=u ∧ d*b=v := by
  let d := u.gcd v
  let a := u/d
  let b := v/d
  have Hd : 0<d := Nat.gcd_pos_of_pos_left _ hu
  have El : d*a=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have Er : d*b=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have Hl : 0<a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at El; omega
  have Hr : 0<b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at Er; omega
  exact ⟨Hd,Hl,Hr,Nat.coprime_div_gcd_div_gcd Hd,El,Er⟩

#print axioms withinC_trace_subset
#print axioms withinC_actual_subset
#print axioms gcd_orders
end OSP.Erdos660
