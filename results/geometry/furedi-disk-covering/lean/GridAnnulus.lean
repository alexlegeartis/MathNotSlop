import AnnularCover

namespace OSP.Furedi

noncomputable def certifiedMass : ℝ := (gridBudget:ℝ)/(N:ℝ)^2

theorem certifiedMass_strict : certifiedMass < (49:ℝ)/20 := by
  norm_num [certifiedMass,gridBudget,N]

def annW (u : ℤ) := max (cdiv (23*N) 30) (cdiv (8*u) 3)
def annH (l u : ℤ) := max (cdiv (13*N-12*l) 13) (cdiv (8*u) 3)

theorem integer_ceil_bound (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) ≤ (cdiv a b : ℝ)*(b : ℝ) := by
  exact_mod_cast cdiv_upper a b hb

theorem rounded_annular_leaf (fekete : FeketeSmallRect)
    (r0 r2 : ℝ) (rs : List ℝ) (l u0 u1 : ℤ)
    (h0 : 0 ≤ r0) (h1 : r0 ≤ 1) (h2 : 0 ≤ r2)
    (hl : (l : ℝ) ≤ (N : ℝ)*r0)
    (hu0 : (N : ℝ)*r0 ≤ (u0 : ℝ)) (hu1 : (N : ℝ)*r2 ≤ (u1 : ℝ))
    (h_rs : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ r2)
    (he : wins (u0^2+cdiv (8*61*annW u1*annH l u1) 100+7*u1^2) = true)
    (total : certifiedMass ≤ r0^2+(rs.map (·^2)).sum) :
    Coverable (r0::rs) unitDisk := by
  let W := annW u1
  let H := annH l u1
  let w : ℝ := (W : ℝ)/(N : ℝ)
  let h : ℝ := (H : ℝ)/(N : ℝ)
  have w0 : (23*N : ℝ) ≤ (W : ℝ)*30 := by
    have hc := integer_ceil_bound (23*N) 30 (by decide)
    have hm : (cdiv (23*N) 30 : ℝ) ≤ (W : ℝ) := by exact_mod_cast le_max_left _ _
    push_cast at hc
    linarith
  have h0b : (13*N : ℝ)-12*(l : ℝ) ≤ (H : ℝ)*13 := by
    have hc := integer_ceil_bound (13*N-12*l) 13 (by decide)
    have hm : (cdiv (13*N-12*l) 13 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_left _ _
    push_cast at hc
    linarith
  have wr : 8*(u1 : ℝ) ≤ (W : ℝ)*3 := by
    have hc := integer_ceil_bound (8*u1) 3 (by decide)
    have hm : (cdiv (8*u1) 3 : ℝ) ≤ (W : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at hc
    linarith
  have hr : 8*(u1 : ℝ) ≤ (H : ℝ)*3 := by
    have hc := integer_ceil_bound (8*u1) 3 (by decide)
    have hm : (cdiv (8*u1) 3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at hc
    linarith
  have hR : 0 < (N : ℝ) := by norm_num [N]
  have hw : (23:ℝ)/30 ≤ w := by
    dsimp [w]; apply (le_div_iff₀ hR).2
    linarith
  have hh : 1-(12:ℝ)/13*r0 ≤ h := by
    dsimp [h]; apply (le_div_iff₀ hR).2
    nlinarith
  have hw2 : (8:ℝ)/3*r2 ≤ w := by
    dsimp [w]; apply (le_div_iff₀ hR).2
    nlinarith
  have hh2 : (8:ℝ)/3*r2 ≤ h := by
    dsimp [h]; apply (le_div_iff₀ hR).2
    nlinarith
  apply annular_cover fekete r0 r2 w h rs h0 h1 h2 hw hh hw2 hh2 h_rs
  let C := cdiv (8*61*W*H) 100
  have hc := integer_ceil_bound (8*61*W*H) 100 (by decide)
  push_cast at hc
  have hcr : 488*(W : ℝ)*(H : ℝ) ≤ (C : ℝ)*100 := by simpa [C] using hc
  have hwin : (u0 : ℝ)^2+(C : ℝ)+7*(u1 : ℝ)^2 < (gridBudget:ℝ) := by
    have hh3 : u0^2+C+7*u1^2 < gridBudget := of_decide_eq_true he
    exact_mod_cast hh3
  have hu0p : 0 ≤ (u0 : ℝ) := (mul_nonneg hR.le h0).trans hu0
  have hu1p : 0 ≤ (u1 : ℝ) := (mul_nonneg hR.le h2).trans hu1
  have e0 := mul_nonneg (sub_nonneg.mpr hu0) (add_nonneg hu0p (mul_nonneg hR.le h0))
  have e1 := mul_nonneg (sub_nonneg.mpr hu1) (add_nonneg hu1p (mul_nonneg hR.le h2))
  have ee := (div_le_iff₀ (sq_pos_of_pos hR)).mp total
  have ww : w*(N : ℝ)=(W : ℝ) := by dsimp [w]; field_simp
  have hh' : h*(N : ℝ)=(H : ℝ) := by dsimp [h]; field_simp
  have wz := congrArg (fun x : ℝ => x*(h*(N : ℝ))) ww
  have hz := congrArg (fun x : ℝ => (W : ℝ)*x) hh'
  have final : (8*(61/100*w*h)+7*r2^2)*((N : ℝ)^2) ≤ ((rs.map (·^2)).sum)*((N : ℝ)^2) := by
    nlinarith only [hcr,hwin,e0,e1,ee,wz,hz]
  exact le_of_mul_le_mul_right final (by positivity)

#print axioms rounded_annular_leaf
end OSP.Furedi
