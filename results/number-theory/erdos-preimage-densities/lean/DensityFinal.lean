import DensityEndpoint

open Filter Topology
open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem levelCount_eq_succImage (f : ℕ → ℕ) (k N : ℕ) :
    levelCount f k N =
    (((Finset.range N).image Nat.succ).filter (fun y => (fibre (Finset.range N) f y).card=k)).card := by
  unfold levelCount
  apply Finset.card_bij (fun y _ => Nat.succ y)
  · intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,h⟩
  · intro x hx y hy h
    exact Nat.succ.inj h
  · intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩

theorem actual_cut_gap (D k N : ℕ) :
    |(levelCount shiftActual k N : ℝ)-levelCount (shiftCut D) k N|
       ≤ 2*((N:ℝ)*tailWeight D) := by
  have H := level_count_transfer (Finset.range N) ((Finset.range N).image Nat.succ)
    shiftActual (shiftCut D) k
  dsimp only at H
  rw [←levelCount_eq_succImage,←levelCount_eq_succImage] at H
  have hc : ((changed (Finset.range N) shiftActual (shiftCut D)).card : ℝ) ≤
      (N:ℝ)*tailWeight D := by
    simpa [changed,shiftActual,shiftCut,Nat.add_left_cancel_iff] using count_tail_le D N
  have h₁ : (levelCount shiftActual k N:ℝ) ≤
      (levelCount (shiftCut D) k N:ℝ) + 2*((changed (Finset.range N) shiftActual (shiftCut D)).card : ℝ) := by exact_mod_cast H.1
  have h₂ : (levelCount (shiftCut D) k N:ℝ) ≤
      (levelCount shiftActual k N:ℝ) + 2*((changed (Finset.range N) shiftActual (shiftCut D)).card : ℝ) := by exact_mod_cast H.2
  rw [abs_le]
  constructor <;> linarith

noncomputable def targetFraction (k N : ℕ) : ℝ := (levelCount shiftActual k N : ℝ)/N
noncomputable def profileFraction (D k N : ℕ) : ℝ :=
  ((∑ x ∈ Finset.range N, profileLevel D k x : ℕ) : ℝ)/N

theorem powerful_shift_density (k : ℕ) :
    ∃ b : ℝ, Tendsto (targetFraction k) atTop (𝓝 b) := by
  let T := fun d : ℕ => Nat.factorial (d+1)
  let p := fun d : ℕ =>
    ((∑ x ∈ Finset.range (T d), profileLevel (d+1) k x : ℕ) : ℝ)/T d
  let err := fun d : ℕ => 2*tailWeight (d+1)+1/((d:ℝ)+1)
  apply density_from_profiles (targetFraction k) (fun d => profileFraction (d+1) k) p err
  · intro d
    exact periodic_density (profileLevel (d+1) k) (Nat.factorial_pos (d+1))
      (profileLevel_periodic (d+1) k) (profileLevel_le_one (d+1) k)
  · have H := tailWeight_tendsto.comp
      (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    have a := (H.const_mul (2:ℝ)).add h
    simpa [err,Function.comp_def,one_div,mul_zero,zero_add] using a
  · intro d
    let D := d+1
    have dpos : 0 < D := by dsimp [D]; omega
    filter_upwards [eventually_ge_atTop (D^2)] with N hN
    have hNpos : 0<N := by
      exact lt_of_lt_of_le (Nat.pow_pos dpos) hN
    have hNp : 0 < (N:ℝ) := by exact_mod_cast hNpos
    have hDp : 0 < (D:ℝ) := by exact_mod_cast dpos
    have hsize : (D:ℝ)^2 ≤ N := by exact_mod_cast hN
    have hdv : (D:ℝ)/N ≤ 1/(D:ℝ) := by
      apply (div_le_div_iff₀ hNp hDp).2
      simpa [pow_two] using hsize
    let y : ℝ := levelCount (shiftCut D) k N
    let z : ℝ := (∑ x ∈ Finset.range N, profileLevel D k x : ℕ)
    have h := level_gap D k N dpos
    dsimp only at h
    have h₁ : y ≤ z+D := by dsimp [y,z]; exact_mod_cast h.1
    have h₂ : z ≤ y+D := by dsimp [y,z]; exact_mod_cast h.2
    have hab : |y-z| ≤ D := by rw [abs_le];constructor <;> linarith
    have hass := abs_sub_le (levelCount shiftActual k N:ℝ) y z
    have hdist : |(levelCount shiftActual k N:ℝ)-z| ≤ 2*((N:ℝ)*tailWeight D)+D :=
      hass.trans (add_le_add (actual_cut_gap D k N) hab)
    unfold targetFraction profileFraction
    dsimp [err]
    change dist ((levelCount shiftActual k N:ℝ)/N) (z/N) ≤ 2*tailWeight D+1/((d:ℝ)+1)
    have eqD : (D:ℝ) = (d:ℝ)+1 := by dsimp [D]; norm_cast
    rw [←eqD]
    rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos hNp]
    have K := (div_le_div_iff_of_pos_right hNp).2 hdist
    have ce : 2*((N:ℝ)*tailWeight D)/(N:ℝ)=2*tailWeight D := by field_simp
    rw [add_div,ce] at K
    exact K.trans (by linarith)

#print axioms powerful_shift_density
end ErdosMultiplicity
