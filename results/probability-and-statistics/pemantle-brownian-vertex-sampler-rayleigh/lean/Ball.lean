import Process
namespace BrownVertex
open Set MeasureTheory Filter Real
open scoped ENNReal
def dsq (p z : Pt) : ℝ := (rr z-rr p)^2 + (xx z-xx p)^2 + (yy z-yy p)^2
def ball (p : Pt) (a : ℝ) : Set Pt := {z | dsq p z < a^2}
lemma dsq_ct (p : Pt) : Continuous (dsq p) := by
  unfold dsq
  exact (((ctR.sub continuous_const).pow 2).add ((ctX.sub continuous_const).pow 2)).add ((ctY.sub continuous_const).pow 2)
lemma ball_open (p : Pt) (a : ℝ) : IsOpen (ball p a) := isOpen_lt (dsq_ct p) continuous_const
lemma ball_center (p : Pt) {a : ℝ} (ha : 0 < a) : p ∈ ball p a := by
  change dsq p p < a^2
  simp [dsq]; positivity
lemma ball_closed_bound (p : Pt) (a : ℝ) : closure (ball p a) ⊆ {z | dsq p z ≤ a^2} :=
  closure_minimal (fun z hz => show dsq p z ≤ a^2 from le_of_lt hz) (isClosed_le (dsq_ct p) continuous_const)
lemma ball_boundary {p z : Pt} {a : ℝ} (hz : z ∈ frontier (ball p a)) : dsq p z = a^2 := by
  apply le_antisymm (ball_closed_bound p a hz.1)
  have hn := hz.2
  rw [(ball_open p a).interior_eq] at hn
  exact le_of_not_gt hn
lemma dsq_coord {p z : Pt} {a : ℝ} (ha : 0 ≤ a) (hz : dsq p z ≤ a^2) :
    |rr z-rr p| ≤ a ∧ |xx z-xx p| ≤ a ∧ |yy z-yy p| ≤ a := by
  have E := hz
  unfold dsq at E
  refine ⟨?_,?_,?_⟩ <;> apply (sq_le_sq₀ (abs_nonneg _) ha).mp <;> rw [sq_abs] <;> nlinarith [sq_nonneg (rr z-rr p),sq_nonneg (xx z-xx p),sq_nonneg (yy z-yy p)]
lemma ball_cmp (p : Pt) {a : ℝ} (ha : 0 ≤ a) : IsCompact (closure (ball p a)) := by
  let l : Pt := (rr p-a,xx p-a,yy p-a)
  let u : Pt := (rr p+a,xx p+a,yy p+a)
  apply (isCompact_Icc (a:=l) (b:=u)).of_isClosed_subset isClosed_closure
  intro z hz
  obtain ⟨r,x,y⟩ := dsq_coord ha (ball_closed_bound p a hz)
  obtain ⟨r1,r2⟩ := abs_le.mp r
  obtain ⟨x1,x2⟩ := abs_le.mp x
  obtain ⟨y1,y2⟩ := abs_le.mp y
  exact ⟨⟨show l.1 ≤ rr z by dsimp [l]; linarith,
      show l.2.1 ≤ xx z by dsimp [l]; linarith,show l.2.2 ≤ yy z by dsimp [l]; linarith⟩,
    ⟨show rr z ≤ u.1 by dsimp [u]; linarith,
      show xx z ≤ u.2.1 by dsimp [u]; linarith,show yy z ≤ u.2.2 by dsimp [u]; linarith⟩⟩
lemma dsq_diff (p : Pt) : ContDiff ℝ 2 (dsq p) := by
  have cR : ContDiff ℝ 2 rr := contDiff_fst
  have cX : ContDiff ℝ 2 xx := contDiff_fst.comp contDiff_snd
  have cY : ContDiff ℝ 2 yy := contDiff_snd.comp contDiff_snd
  unfold dsq
  exact (((cR.sub contDiff_const).pow 2).add ((cX.sub contDiff_const).pow 2)).add ((cY.sub contDiff_const).pow 2)
lemma d2q (a b : ℝ) : ∀ t, deriv (fun s : ℝ => (s-a)^2+b) t = 2*(t-a) := by
  intro t
  convert! (((hasDerivAt_id t).sub_const a).pow 2 |>.add_const b).deriv using 1 <;> simp [id] <;> ring
lemma d2q2 (a b t : ℝ) : deriv (deriv (fun s : ℝ => (s-a)^2+b)) t = 2 := by
  rw [show deriv (fun s : ℝ => (s-a)^2+b) = (fun t => 2*(t-a)) from funext (d2q a b)]
  convert! (((hasDerivAt_id t).sub_const a).const_mul 2).deriv using 1 <;> simp [id] <;> ring
lemma lap_dsq (p z : Pt) : lap (dsq p) z = 6 := by
  unfold lap
  have Hr : (fun r : ℝ => dsq p (r,xx z,yy z)) = fun r => (r-rr p)^2+((xx z-xx p)^2+(yy z-yy p)^2) := by
    funext r; unfold dsq rr xx yy; ring
  have Hx : (fun x : ℝ => dsq p (rr z,x,yy z)) = fun x => (x-xx p)^2+((rr z-rr p)^2+(yy z-yy p)^2) := by
    funext x; unfold dsq rr xx yy; ring
  have Hy : (fun y : ℝ => dsq p (rr z,xx z,y)) = fun y => (y-yy p)^2+((rr z-rr p)^2+(xx z-xx p)^2) := by
    funext y; unfold dsq rr xx yy; ring
  rw [Hr,Hx,Hy,d2q2,d2q2,d2q2]; norm_num
variable {Ω : Type*} [MeasurableSpace Ω] {M : BrownianFamily Ω} (H : ExitFacts M)
include H in
lemma ball_occ (p : Pt) {a : ℝ} (ha : 0 < a) : (occ M p (ball p a)).real univ = a^2/3 := by
  letI : IsProbabilityMeasure (exitLaw M p (ball p a)) :=
    H.exit_prob p _ (ball_open p a) (ball_cmp p ha.le) (ball_center p ha)
  have E := (H.dynkin p (ball p a) univ (dsq p) (ball_open p a) (ball_cmp p ha.le)
      (ball_center p ha) isOpen_univ (subset_univ _) (dsq_diff p).contDiffOn).2.2
  have bd := (H.exit_frontier p _ (ball_open p a) (ball_cmp p ha.le) (ball_center p ha)).mono
    (fun z hz => ball_boundary hz)
  rw [integral_congr_ae (show dsq p =ᵐ[exitLaw M p (ball p a)] (fun _ => a^2) from bd),
    integral_const,probReal_univ,one_smul] at E
  simp_rw [lap_dsq] at E
  rw [integral_const] at E
  simp [dsq,smul_eq_mul] at E
  linarith
lemma small_ball_sub {e d : ℝ} (he : 0 < e) (ht : e ≤ 1/4) (hd : d ≤ e/2) :
    ball (start e) (e/16) ⊆ D d true := by
  intro z hz
  have H := dsq_coord (by positivity : 0 ≤ e/16) (le_of_lt hz)
  simp [start,rr,xx,yy] at H
  obtain ⟨rl,ru⟩ := abs_le.mp H.1
  obtain ⟨xl,xu⟩ := abs_le.mp H.2.1
  obtain ⟨yl,yu⟩ := abs_le.mp H.2.2
  have r0 : 15*e/16 ≤ rr z := by dsimp [rr]; linarith
  have rm : rr z ≤ 17*e/16 := by dsimp [rr]; linarith
  have x0 : 3*e/16 ≤ xx z := by dsimp [xx]; linarith
  have xm : xx z ≤ 5*e/16 := by dsimp [xx]; linarith
  have y0 : 3*e/16 ≤ yy z := by dsimp [yy]; linarith
  have ym : yy z ≤ 5*e/16 := by dsimp [yy]; linarith
  have hx : 0 < xx z := by linarith
  have hy : 0 < yy z := by linarith
  refine ⟨by linarith,by linarith,⟨?_,?_⟩,Or.inr ⟨hx,hy⟩⟩
  · rw [abs_of_pos (mul_pos sqrt_two_pos hx)]
    nlinarith [mul_pos (sub_pos.mpr sqrt_two_lt) hx]
  · rw [abs_of_pos (mul_pos sqrt_two_pos hy)]
    nlinarith [mul_pos (sub_pos.mpr sqrt_two_lt) hy]
lemma small_ball_lap {e : ℝ} (he : 0 < e) {z : Pt}
    (hz : z ∈ ball (start e) (e/16)) :
    144/(4913*e) ≤ lap g z := by
  have H := dsq_coord (by positivity : 0 ≤ e/16) (le_of_lt hz)
  simp [start,rr,xx,yy] at H
  obtain ⟨rl,ru⟩ := abs_le.mp H.1
  obtain ⟨xl,xu⟩ := abs_le.mp H.2.1
  obtain ⟨yl,yu⟩ := abs_le.mp H.2.2
  have r0 : 15*e/16 ≤ rr z := by dsimp [rr]; linarith
  have rm : rr z ≤ 17*e/16 := by dsimp [rr]; linarith
  have x0 : 3*e/16 ≤ xx z := by dsimp [xx]; linarith
  have y0 : 3*e/16 ≤ yy z := by dsimp [yy]; linarith
  have rp : 0 < rr z := by linarith
  rw [lap_g rp]
  have hxy := mul_le_mul x0 y0 (by positivity : 0 ≤ 3*e/16) (by linarith : 0 ≤ xx z)
  have hrr := pow_le_pow_left₀ rp.le rm 3
  calc 144/(4913*e) = ((3*e/16)*(3*e/16))/((17*e/16)^3) := by field_simp; ring
    _ ≤ (xx z*yy z)/((17*e/16)^3) := div_le_div_of_nonneg_right hxy (by positivity)
    _ ≤ (xx z*yy z)/(rr z)^3 := div_le_div_of_nonneg_left (mul_nonneg (by linarith : 0 ≤ xx z) (by linarith : 0 ≤ yy z)) (pow_pos rp 3) hrr
end BrownVertex
