import Shift
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

theorem erase_nonempty {s : Finset E} {i : E} (hc : 2≤s.card) (hi : i∈s) : (s.erase i).Nonempty := by
  rw [←card_pos,card_erase_of_mem hi]; omega

theorem select_facet {s : Finset E} {x : E} {w : E→ℝ} (hw : Bary s w x)
    (hp : ∀ i∈s,0 < w i) (hcard : 2≤s.card) {R c : ℝ} (hR : ∀ i∈s,sq i≤R) (hc0 : 0≤c) (hc1 : c<1) :
    ∃ i∈s,∃ q, Nearest (s.erase i) x q ∧
      cost x q R c ≤ (c+(1-c)/((s.card:ℝ)-1)^2)*(R-sq x) ∧
      (0 < c → radial s x ≠ 0 → 0 < R-sq x →
        cost x q R c < (c+(1-c)/((s.card:ℝ)-1)^2)*(R-sq x)) := by
  let b := trial s x c
  let D := ((s.card:ℝ)-1)^2
  let a := 1-c
  have ha : 0<a := sub_pos.mpr hc1
  have hD : 0<D := sq_pos_of_pos (sub_pos.mpr (by exact_mod_cast (show 1<s.card by omega)))
  have hD0 : D≠0 := hD.ne'
  have hres : 0≤R-sq x := residual_nonneg (mem_hull_iff.mpr ⟨w,hw⟩) hR
  obtain ⟨u,hu⟩ := shift_weights hw (radial_mem s x) (c/(1-c))
  have hu' : AffWeights s u b := hu
  by_cases h : ∀ i∈s,0≤u i
  · have hb : b∈hull s := mem_hull_iff.mpr ⟨u,h,hu'.1,hu'.2⟩
    obtain ⟨i,hi,y,hy,hycost⟩:=facet_exists hb hcard hR
    obtain ⟨q,hq⟩:=nearest_exists (erase_nonempty hcard hi) x
    have Hcmp := proj_trial_comparison (b:=b) hq hy
    have hqS := hull_mono (erase_subset i s) hq.1
    have Hcost := trial_cost (x:=x) hqS (c:=c) (R:=R) hc1
    have hDiff := trial_diff s x c
    have HA : a*sq (x-b)=(c^2/a)*sq (radial s x) := by
      change a*sq (x-trial s x c)=_ 
      rw [hDiff]; dsimp [a]; field_simp [show 1-c≠0 by linarith]
    have HB : sq x≤sq b := by
      change sq x≤sq (trial s x c)
      rw [trial_norm]
      have hpos : 0≤c/(1-c) := div_nonneg hc0 (sub_nonneg.mpr hc1.le)
      nlinarith [mul_nonneg (show 0≤2*(c/(1-c))+(c/(1-c))^2 by positivity) (sq_nonneg' (radial s x))]
    have HC : cost x q R c ≤ c*(R-sq x)+a*((R-sq b)/D) := by
      change cost x q R c ≤ _
      have H1 := mul_le_mul_of_nonneg_left Hcmp ha.le
      have H2 := mul_le_mul_of_nonneg_left hycost ha.le
      rw [sq_sub_comm b y] at H2
      change cost x q R c=a*sq (q-b)+c*(R-sq x)-(c^2/a)*sq (radial s x) at Hcost
      linarith
    have HH : c*(R-sq x)+a*((R-sq x)/D)=(c+a/D)*(R-sq x) := by ring
    have Hbound : cost x q R c ≤ (c+a/D)*(R-sq x) := by
      rw [←HH]
      have Hdiv : (R-sq b)/D ≤ (R-sq x)/D := div_le_div_of_nonneg_right (sub_le_sub_left HB R) hD.le
      have Hmul := mul_le_mul_of_nonneg_left Hdiv ha.le
      linarith
    refine ⟨i,hi,q,hq,Hbound,fun hc hrad hr=>?_⟩
    have HB' : sq x<sq b := by
      change sq x<sq (trial s x c)
      rw [trial_norm]
      have hpos : 0 < c/(1-c) := div_pos hc (sub_pos.mpr hc1)
      have hrp : 0<sq (radial s x) := lt_of_le_of_ne (sq_nonneg' _) (fun h=>hrad (sq_eq_zero.mp h.symm))
      exact lt_add_of_pos_right _ (mul_pos (by positivity) hrp)
    rw [←HH]
    have Hdiv : (R-sq b)/D < (R-sq x)/D := div_lt_div_of_pos_right (sub_lt_sub_left HB' R) hD
    have Hmul := mul_lt_mul_of_pos_left Hdiv ha
    linarith
  · push_neg at h
    obtain ⟨i,hi,t,ht,ht1,hy⟩ := ray_boundary hw hu' hp h
    obtain ⟨q,hq⟩ := nearest_exists (erase_nonempty hcard hi) x
    have Hcmp := proj_ray_comparison ht ht1 hq hy
    have hqS := hull_mono (erase_subset i s) hq.1
    have hxS := mem_hull_iff.mpr ⟨w,hw⟩
    have Hcost := trial_cost (x:=x) hqS (c:=c) (R:=R) hc1
    have HcostX := trial_cost (x:=x) hxS (c:=c) (R:=R) hc1
    have H1 := mul_le_mul_of_nonneg_left Hcmp ha.le
    change cost x q R c=a*sq (q-b)+c*(R-sq x)-(c^2/a)*sq (radial s x) at Hcost
    change cost x x R c=a*sq (x-b)+c*(R-sq x)-(c^2/a)*sq (radial s x) at HcostX
    have hxx : cost x x R c=c*(R-sq x) := by simp [cost,sq]
    have HC : cost x q R c≤c*(R-sq x) := by rw [hxx] at HcostX; linarith
    have H : 0≤(a/D)*(R-sq x) := mul_nonneg (div_nonneg ha.le hD.le) hres
    refine ⟨i,hi,q,hq,?_,fun hc hrad hr=>?_⟩
    · change cost x q R c≤(c+a/D)*(R-sq x); nlinarith
    · change cost x q R c<(c+a/D)*(R-sq x)
      have H' := mul_pos (div_pos ha hD) hr
      nlinarith

end BF
