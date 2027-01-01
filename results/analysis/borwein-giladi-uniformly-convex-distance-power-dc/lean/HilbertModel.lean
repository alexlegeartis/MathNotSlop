import SmoothMax
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set Metric Filter Topology BigOperators
open scoped ENNReal lp ContDiff
namespace BG
noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2
def e (i : ℕ) : H := lp.single 2 i 1
@[simp] lemma e_self (i : ℕ) : e i i=1 := lp.single_apply_self ..
lemma e_ne {i j : ℕ} (h : j≠i) : e i j=0 := lp.single_apply_ne 2 i 1 h
@[simp] lemma e_norm (i : ℕ) : ‖e i‖=1 := by rw [e,lp.norm_single (by norm_num)]; norm_num
lemma coord_le (x : H) (i : ℕ) : |x i|≤‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) x i
lemma coords_sq (x : H) {i j : ℕ} (hne : i≠j) : |x i|^2+|x j|^2≤‖x‖^2 := by
  have hs := lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x
  have hh := hs.summable.sum_le_tsum ({i,j}:Finset ℕ) (by intro k hk; positivity)
  have he := hs.tsum_eq
  rw [he,Finset.sum_pair hne] at hh
  simpa [Real.norm_eq_abs, Real.rpow_natCast] using hh
lemma e_orth {i j : ℕ} (hne : j≠i) : inner ℝ (e i) (e j)=0 := by
  rw [e,lp.inner_single_left]
  simp [e_ne hne.symm]

def hpoint {p : ℝ} (g : Gaps p) (i : ℕ) : H := g.t i • e 0+e (i+1)
def hC {p : ℝ} (g : Gaps p) : Set H := range (hpoint g)
lemma hpoint_zero {p : ℝ} (g : Gaps p) (i : ℕ) : hpoint g i 0=g.t i := by
  change g.t i * e 0 0 + e (i+1) 0 = g.t i
  simp [e_ne (by omega : 0≠i+1)]
lemma hpoint_succ {p : ℝ} (g : Gaps p) (i : ℕ) : hpoint g i (i+1)=1 := by
  change g.t i * e 0 (i+1) + e (i+1) (i+1) = 1
  simp [e_ne (by omega : i+1≠0)]
lemma hpoint_other {p : ℝ} (g : Gaps p) {i j : ℕ} (hij : j≠i) :
    hpoint g i (j+1)=0 := by
  change g.t i * e 0 (j+1) + e (i+1) (j+1) = 0
  simp [e_ne (by omega : j+1≠0),e_ne (by omega : j+1≠i+1)]
lemma hC_nonempty {p : ℝ} (g : Gaps p) : (hC g).Nonempty := range_nonempty _
lemma hC_no0 {p : ℝ} (g : Gaps p) : (0:H)∉hC g := by
  rintro ⟨i,hi⟩
  have h := congrArg (fun x : H=>x (i+1)) hi
  simp [hpoint_succ] at h
lemma hpoint_norm_le {p : ℝ} (g : Gaps p) (i : ℕ) : ‖hpoint g i‖≤2 := by
  unfold hpoint
  calc
    _ ≤ ‖g.t i • e 0‖+‖e (i+1)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_smul,e_norm,e_norm,Real.norm_of_nonneg (g.t_pos i).le]; linarith [g.t_small i]
lemma hC_bounded {p : ℝ} (g : Gaps p) : Bornology.IsBounded (hC g) := by
  apply (isBounded_closedBall (x:=(0:H)) (r:=2)).subset
  rintro _ ⟨i,rfl⟩
  exact mem_closedBall_zero_iff.mpr (hpoint_norm_le g i)
lemma hpoint_sep {p : ℝ} (g : Gaps p) {i j : ℕ} (hij : i≠j) :
    1≤dist (hpoint g i) (hpoint g j) := by
  rw [dist_eq_norm]
  have h := coord_le (hpoint g i-hpoint g j) (i+1)
  simpa [lp.coeFn_sub,hpoint_succ,hpoint_other g hij] using h
lemma hC_closed {p : ℝ} (g : Gaps p) : IsClosed (hC g) := by
  rw [←closure_eq_iff_isClosed]
  apply subset_antisymm ?_ subset_closure
  intro x hx
  obtain ⟨c,hc,hxc⟩ := Metric.mem_closure_iff.1 hx (1/3) (by norm_num)
  obtain ⟨i,rfl⟩ := hc
  by_contra hn
  have hd : 0<dist x (hpoint g i) := dist_pos.mpr (fun he=>hn ⟨i,he.symm⟩)
  obtain ⟨d,hd1,hxd⟩ := Metric.mem_closure_iff.1 hx (min (1/3) (dist x (hpoint g i)/2))
    (lt_min (by norm_num) (by positivity))
  obtain ⟨j,rfl⟩ := hd1
  have hij : i≠j := by
    intro he; subst j
    have hh := hxd.trans_le (min_le_right _ _)
    linarith
  have hdist := dist_triangle (hpoint g i) x (hpoint g j)
  rw [dist_comm (hpoint g i) x] at hdist
  linarith [hpoint_sep g hij,hxd.trans_le (min_le_left _ _)]

def tailProject : H→ₗ[ℝ] H where
  toFun x := x-(x 0)•e 0
  map_add' x y := by simp [lp.coeFn_add,add_smul]; abel
  map_smul' t x := by simp [lp.coeFn_smul,smul_sub,mul_smul]
lemma tailProject_point {p : ℝ} (g : Gaps p) (i : ℕ) :
    tailProject (hpoint g i)=e (i+1) := by
  change hpoint g i-(hpoint g i 0)•e 0=e (i+1)
  rw [hpoint_zero,hpoint]; abel
theorem hC_dc {p : ℝ} (g : Gaps p) : DCSet (hC g) := by
  apply dc_of_sphere_projection tailProject
  · rintro _ ⟨i,rfl⟩; rw [tailProject_point,e_norm]
  · rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ he
    rw [tailProject_point,tailProject_point] at he
    by_cases hij : i=j
    · simp [hij]
    · have h := congrArg (fun x : H => x (i+1)) he
      simp [e_ne (by omega : i+1≠j+1)] at h
theorem hC_repr {p : ℝ} (g : Gaps p) : DCRepresentable (hC g) :=
  hilbert_dc_repr _ (hC_closed g) (hC_nonempty g)

/-- Gap smoothing scale small relative to both adjacent gaps; works without
    any monotonicity assumption on gap lengths. -/
def tau {p : ℝ} (g : Gaps p) (i : ℕ) := min (g.ell i) (g.ell (i-1))/1000
lemma tau_pos {p : ℝ} (g : Gaps p) (i : ℕ) : 0<tau g i := by
  unfold tau; exact div_pos (lt_min (g.ell_pos _) (g.ell_pos _)) (by norm_num)
lemma ell_small {p : ℝ} (g : Gaps p) (i : ℕ) : g.ell i<1/100 := by
  linarith [g.step i,g.t_small i,g.t_pos (i+1)]
lemma tau_small {p : ℝ} (g : Gaps p) (i : ℕ) : tau g i<1 := by
  unfold tau; linarith [min_le_left (g.ell i) (g.ell (i-1)),ell_small g i]
lemma Gaps.mid_antitone {p : ℝ} (g : Gaps p) : Antitone g.mid := by
  intro i j hij
  unfold Gaps.mid
  linarith [g.decreasing.antitone hij,g.decreasing.antitone (by omega : i+1≤j+1)]
lemma tau_mid_sep {p : ℝ} (g : Gaps p) (i j : ℕ) :
    500*tau g i≤|g.mid j-g.t i| := by
  unfold tau
  rcases le_or_gt i j with hij|hij
  · have hh := g.mid_antitone hij
    have hh' : g.mid i=g.t i-g.ell i/2 := by rw [g.mid_eq]; linarith [g.step i]
    rw [abs_of_nonpos (by linarith [g.ell_pos i] : g.mid j-g.t i≤0)]
    linarith [min_le_left (g.ell i) (g.ell (i-1))]
  · have hi : i=(i-1)+1 := by omega
    have hh := g.mid_antitone (show j ≤ i-1 by omega)
    have hh' := g.mid_eq (i-1)
    rw [←hi] at hh'
    rw [abs_of_nonneg (by linarith [g.ell_pos (i-1)] : 0≤g.mid j-g.t i)]
    linarith [min_le_right (g.ell i) (g.ell (i-1))]

abbrev V (p : ℝ≥0∞) := WithLp p (ℝ × EuclideanSpace ℝ (Fin 2))
variable (p : ℝ≥0∞) [Fact (1≤p)]
def pair2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a,b]
lemma pair2_norm (a b : ℝ) : ‖pair2 a b‖=eu2 a b := by
  rw [PiLp.norm_eq_of_L2]
  simp [pair2,eu2,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

def wgt (g : Gaps p.toReal) (i : ℕ) := (1-(tau g i)^p.toReal)^(1/p.toReal)
lemma wgt_pos (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) : 0<wgt p g i := by
  unfold wgt
  have h := (Real.rpow_lt_rpow_iff (tau_pos g i).le (by norm_num) hp).2 (tau_small g i)
  rw [Real.one_rpow] at h
  exact Real.rpow_pos_of_pos (by linarith) _
lemma wgt_pow (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) :
    (wgt p g i)^p.toReal=1-(tau g i)^p.toReal := by
  unfold wgt
  have h := (Real.rpow_le_rpow_iff (tau_pos g i).le (by norm_num) hp).2 (tau_small g i).le
  rw [Real.one_rpow] at h
  rw [←Real.rpow_mul (by linarith),div_mul_cancel₀ _ hp.ne',Real.rpow_one]

def L (g : Gaps p.toReal) (i : ℕ) : H→ₗ[ℝ] V p where
  toFun x := WithLp.toLp p (wgt p g i*x (i+1),pair2 (x 0/10) (tau g i*x (i+1)))
  map_add' x y := by
    rw [←WithLp.toLp_add]
    apply congrArg (WithLp.toLp p)
    apply Prod.ext
    · change wgt p g i*(x (i+1)+y (i+1))=wgt p g i*x (i+1)+wgt p g i*y (i+1)
      ring
    · ext j
      fin_cases j
      · change (x 0+y 0)/10=x 0/10+y 0/10
        ring
      · change tau g i*(x (i+1)+y (i+1))=tau g i*x (i+1)+tau g i*y (i+1)
        ring
  map_smul' t x := by
    rw [←WithLp.toLp_smul]
    apply congrArg (WithLp.toLp p)
    apply Prod.ext
    · change wgt p g i*(t*x (i+1))=t*(wgt p g i*x (i+1))
      ring
    · ext j
      fin_cases j
      · change (t*x 0)/10=t*(x 0/10)
        ring
      · change tau g i*(t*x (i+1))=t*(tau g i*x (i+1))
        ring
def M (g : Gaps p.toReal) (i : ℕ) (x : H) := ‖L p g i x‖
lemma M_nonneg (g : Gaps p.toReal) (i : ℕ) (x : H) : 0≤M p g i x := norm_nonneg _
lemma M_add (g : Gaps p.toReal) (i : ℕ) (x y : H) : M p g i (x+y)≤M p g i x+M p g i y := by
  unfold M; rw [map_add]; exact norm_add_le _ _
lemma M_hom (g : Gaps p.toReal) (i : ℕ) (a : ℝ) (x : H) :
    M p g i (a•x) = |a| * M p g i x := by unfold M; rw [map_smul,norm_smul,Real.norm_eq_abs]
lemma M_formula (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    M p g i x = ((1-(tau g i)^p.toReal)*|x (i+1)|^p.toReal+
        ((x 0/10)^2+(tau g i*x (i+1))^2)^(p.toReal/2))^(1/p.toReal) := by
  unfold M
  rw [WithLp.prod_norm_eq_add hp]
  change ((|wgt p g i*x (i+1)|)^p.toReal+‖pair2 (x 0/10) (tau g i*x (i+1))‖^p.toReal)^(1/p.toReal)=_
  rw [pair2_norm,abs_mul,abs_of_pos (wgt_pos p hp g i),
    Real.mul_rpow (wgt_pos p hp g i).le (abs_nonneg _),wgt_pow p hp]
  unfold eu2
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),show (1/2:ℝ)*p.toReal=p.toReal/2 by ring]
lemma M_eq_of_coords (g : Gaps p.toReal) (i : ℕ) (x y : H)
    (h0 : x 0=y 0) (hi : x (i+1)=y (i+1)) : M p g i x=M p g i y := by
  unfold M; congr 1; change WithLp.toLp p _=WithLp.toLp p _; rw [h0,hi]
lemma M_e0 (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) : M p g i (e 0)=1/10 := by
  rw [M_formula p hp,e_self,e_ne (by omega : i+1≠0),abs_zero,Real.zero_rpow hp.ne']
  simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,zero_mul,zero_add]
  rw [show (1/10:ℝ)^2=(1/10:ℝ)^(2:ℝ) by simp,←Real.rpow_mul (by norm_num),←Real.rpow_mul (by norm_num)]
  rw [show (2:ℝ)*(p.toReal/2*(1/p.toReal))=1 by field_simp,Real.rpow_one]
lemma M_ei (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) : M p g i (e (i+1))=1 := by
  rw [M_formula p hp,e_self,e_ne (by omega : 0≠i+1),abs_one,Real.one_rpow,mul_one,zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  rw [mul_one,←Real.rpow_natCast,←Real.rpow_mul (tau_pos g i).le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p.toReal/2)=p.toReal by ring]
  rw [show 1-(tau g i)^p.toReal+(tau g i)^p.toReal=1 by ring,Real.one_rpow]
lemma M_bound (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    M p g i x≤|x 0|/10+|x (i+1)| := by
  have hE : M p g i x=M p g i (x 0•e 0+x (i+1)•e (i+1)) := by
    apply M_eq_of_coords
    · change x 0=x 0*e 0 0+x (i+1)*e (i+1) 0
      simp [e_ne (by omega : 0≠i+1)]
    · change x (i+1)=x 0*e 0 (i+1)+x (i+1)*e (i+1) (i+1)
      simp [e_ne (by omega : i+1≠0)]
  rw [hE]
  have h := M_add p g i (x 0•e 0) (x (i+1)•e (i+1))
  rw [M_hom p g i,M_hom p g i,M_e0 p hp,M_ei p hp,mul_one] at h
  linarith

end
end BG
