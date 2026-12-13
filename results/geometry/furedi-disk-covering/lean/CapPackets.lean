import RemoveZeros
namespace OSP.Furedi

theorem gridNpos : 0 < (N:ℝ) := by norm_num [N]
theorem gridNposInt : 0 < N := by norm_num [N]

theorem ucos_int_range {l : ℤ} (h0 : 0≤l) (hl : l≤N) : 0 ≤ ucos l ∧ ucos l ≤ N := by
  let a := N2-l*l
  have hn := gridNposInt
  have h0a : 0≤a := by
    unfold a N2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤N+l by omega)]
  have hab : a≤N*N := by unfold a N2; nlinarith
  obtain ⟨r0,rf,_⟩ := fsqrt_sq_bounds a h0a
  have hrf : fsqrt a≤N := by nlinarith [mul_nonneg r0 r0]
  change 0≤ csqrt a ∧ csqrt a≤N
  unfold csqrt
  dsimp only
  split
  · exact ⟨r0,hrf⟩
  · rename_i hne
    refine ⟨by omega,?_⟩
    by_contra! p
    have e : fsqrt a=N := by omega
    apply hne
    nlinarith

theorem pair_int_upper {l m : ℤ} (h0 : 0≤l) (h1 : l≤N) (g0 : 0≤m) (g1 : m≤N) :
    cdiv (ucos l*ucos m-l*m) N ≤ N := by
  have hn := gridNposInt
  obtain ⟨h0a,h1a⟩ := ucos_int_range h0 h1
  obtain ⟨h0b,h1b⟩ := ucos_int_range g0 g1
  have p := mul_le_mul h1a h1b h0b hn.le
  have prod := mul_nonneg h0 g0
  have r : -(N*N)≤ -(ucos l*ucos m-l*m) := by linarith
  have q := Int.ediv_le_ediv (c:=N) hn r
  rw [← Int.neg_mul, Int.mul_ediv_cancel _ (ne_of_gt hn)] at q
  unfold cdiv
  omega

theorem sqrt_scaled_grid (r : ℝ) :
    Real.sqrt ((N:ℝ)^2-((N:ℝ)*r)^2)=(N:ℝ)*Real.sqrt (1-r^2) := by
  have h : (N:ℝ)^2-((N:ℝ)*r)^2=(N:ℝ)^2*(1-r^2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq gridNpos.le]

theorem cap_at_one : Coverable [0] (upperCap ((N:ℝ)/(N:ℝ))) := by
  have h := single_upper_cap 0 (by norm_num) (by norm_num)
  simpa [ne_of_gt gridNpos] using h

theorem single_grid_cap {l : ℤ} {r : ℝ}
    (h0 : 0≤l) (hr0 : 0≤r) (hr1 : r≤1) (hlr : (l:ℝ)≤(N:ℝ)*r) :
    Coverable [r] (upperCap ((ucos l:ℝ)/(N:ℝ))) := by
  have hnr : (N:ℝ)*r≤(N:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hr1 gridNpos.le
  have h := ucos_upper l ((N:ℝ)*r) h0 hlr hnr
  rw [sqrt_scaled_grid] at h
  have h' := (le_div_iff₀ gridNpos).2 (by simpa only [mul_comm] using h :
    Real.sqrt (1-r^2)*(N:ℝ) ≤ (ucos l:ℝ))
  exact (single_upper_cap r hr1 hr0).mono fun _ q => ⟨q.1,h'.trans q.2⟩

theorem double_grid_cap (source : TwoCapSource) {l m : ℤ} {r s : ℝ}
    (h0 : 0≤l) (g0 : 0≤m) (hr0 : 0≤r) (hr1 : r≤1) (hs0 : 0≤s) (hs1 : s≤1)
    (hlr : (l:ℝ)≤(N:ℝ)*r) (hms : (m:ℝ)≤(N:ℝ)*s) :
    Coverable [r,s] (upperCap ((cdiv (ucos l*ucos m-l*m) N:ℝ)/(N:ℝ))) := by
  have rr : (N:ℝ)*r≤(N:ℝ) := by simpa using mul_le_mul_of_nonneg_left hr1 gridNpos.le
  have ss : (N:ℝ)*s≤(N:ℝ) := by simpa using mul_le_mul_of_nonneg_left hs1 gridNpos.le
  have h := paircut_upper l m ((N:ℝ)*r) ((N:ℝ)*s) h0 g0 hlr hms rr ss
  rw [sqrt_scaled_grid, sqrt_scaled_grid] at h
  have h' := (div_le_iff₀ gridNpos).mp h
  have e : Real.sqrt (1-r^2)*Real.sqrt (1-s^2)-r*s ≤
      (cdiv (ucos l*ucos m-l*m) N:ℝ)/(N:ℝ) := by
    apply (le_div_iff₀ gridNpos).2
    apply le_of_mul_le_mul_right _ gridNpos
    nlinarith only [h']
  exact (source r s hr0 hr1 hs0 hs1).mono fun _ q => ⟨q.1,e.trans q.2⟩

#print axioms double_grid_cap
#print axioms pair_int_upper
end OSP.Furedi
