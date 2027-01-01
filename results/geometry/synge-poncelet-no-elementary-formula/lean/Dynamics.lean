import Triangle
import Contact
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology
open scoped BigOperators
namespace Synge
noncomputable section
def tr : ℝ := -1/2
def ph (z : ℝ) (n : ℕ) : ℝ := Real.pi/6+tr^n*z
def PS (u : ℝ) : ℝ := 2*Real.sin u*Real.cos u^3
def rr (u : ℝ) : ℝ := 2*Real.sin u*(1-Real.sin u)
def uu (u : ℝ) : ℝ := 2*Real.sin u-1
def rad (z : ℝ) (n : ℕ) : ℝ := (1/2)^n*PS (ph z 0)/PS (ph z n)
def inc (z : ℝ) (n : ℕ) : ℝ := (-1:ℝ)^n*rad z n*uu (ph z n)
def ctr (z : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, inc z i
def lim (z : ℝ) : ℝ := ∑' n, inc z n
def Good (z : ℝ) : Prop := 0<ph z 0 ∧ ph z 0<Real.pi/2
lemma ph_succ (z : ℝ) (n : ℕ) : ph z (n+1)=(Real.pi/2-ph z n)/2 := by
  unfold ph tr
  rw [pow_succ]
  ring
lemma ph_bounds {z : ℝ} (hz : Good z) (n : ℕ) : 0<ph z n ∧ ph z n<Real.pi/2 := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [ph_succ]; constructor <;> linarith [Real.pi_pos,ih.1,ih.2]
lemma sin_bounds {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) : 0<Real.sin u ∧ Real.sin u<1 := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos]),?_⟩
  have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤u) le_rfl hu'
  simpa using hh
lemma cos_pos_range {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) : 0<Real.cos u :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hu'⟩
lemma PS_pos {z : ℝ} (hz : Good z) (n : ℕ) : 0<PS (ph z n) := by
  have h := ph_bounds hz n
  exact mul_pos (mul_pos (by norm_num) (sin_bounds h.1 h.2).1) (pow_pos (cos_pos_range h.1 h.2) _)
lemma rr_pos {z : ℝ} (hz : Good z) (n : ℕ) : 0<rr (ph z n) := by
  have h := ph_bounds hz n
  have hs := sin_bounds h.1 h.2
  exact mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)
lemma rr_le (u : ℝ) : rr u ≤ 1/2 := by
  unfold rr
  nlinarith [sq_nonneg (Real.sin u-1/2)]
lemma uu_bound (u : ℝ) : |uu u|≤3 := by
  apply abs_le.mpr
  unfold uu
  constructor <;> linarith [Real.sin_le_one u,Real.neg_one_le_sin u]
lemma rad_zero {z : ℝ} (hz : Good z) : rad z 0=1 := by
  simp [rad,(PS_pos hz 0).ne']
lemma rad_succ {z : ℝ} (hz : Good z) (n : ℕ) :
    rad z (n+1)=rad z n*rr (ph z n) := by
  have he : PS (ph z n)=2*rr (ph z n)*PS (ph z (n+1)) := by
    rw [ph_succ]
    exact radius_step _
  unfold rad
  rw [pow_succ,he]
  field_simp [(PS_pos hz (n+1)).ne',(rr_pos hz n).ne']
  <;> ring
lemma rad_pos {z : ℝ} (hz : Good z) (n : ℕ) : 0<rad z n := by
  unfold rad
  exact div_pos (mul_pos (pow_pos (by norm_num) _) (PS_pos hz 0)) (PS_pos hz n)
lemma rad_bound {z : ℝ} (hz : Good z) (n : ℕ) : rad z n ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => simp [rad_zero hz]
  | succ n ih =>
    rw [rad_succ hz,pow_succ]
    exact mul_le_mul ih (rr_le _) (rr_pos hz n).le (pow_nonneg (by norm_num) _)
lemma rad_tendsto {z : ℝ} (hz : Good z) : Tendsto (rad z) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (rad_pos hz n).le) (rad_bound hz)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma inc_bound {z : ℝ} (hz : Good z) (n : ℕ) : ‖inc z n‖≤(1/2:ℝ)^n*3 := by
  unfold inc
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,abs_neg,abs_one,one_pow,one_mul,
    Real.norm_eq_abs,abs_of_pos (rad_pos hz n),Real.norm_eq_abs]
  exact mul_le_mul (rad_bound hz n) (uu_bound _) (abs_nonneg _) (pow_nonneg (by norm_num) _)
lemma inc_sum {z : ℝ} (hz : Good z) : Summable (inc z) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right 3)
  exact inc_bound hz
lemma ctr_tendsto {z : ℝ} (hz : Good z) : Tendsto (ctr z) atTop (𝓝 (lim z)) :=
  (inc_sum hz).hasSum.tendsto_sum_nat
lemma ctr_succ (z : ℝ) (n : ℕ) : ctr z (n+1)=ctr z n+inc z n := by simp [ctr,Finset.sum_range_succ]
def normVertex (u : ℝ) (i : Fin 3) : ℝ × ℝ :=
  if i=0 then (1,0) else if i=1 then (-Real.cos (2*u),Real.sin (2*u))
  else (-Real.cos (2*u),-Real.sin (2*u))
def normContact (u : ℝ) (i : Fin 3) : ℝ × ℝ :=
  if i=0 then (uu u-rr u,0) else if i=1 then (uu u+rr u*Real.sin u,rr u*Real.cos u)
  else (uu u+rr u*Real.sin u,-(rr u*Real.cos u))
def transform (z : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ctr z n+(-1:ℝ)^n*rad z n*p.1,rad z n*p.2)
def vertex (z : ℝ) (n : ℕ) (i : Fin 3) : ℝ × ℝ := transform z n (normVertex (ph z n) i)
def touch (z : ℝ) (n : ℕ) (i : Fin 3) : ℝ × ℝ := transform z n (normContact (ph z n) i)
lemma normVertex_initial (z : ℝ) (i : Fin 3) :
    normVertex (ph z 0) i =
    if i=0 then (1,0) else if i=1 then (-Real.cos (2*(Real.pi/6+z)),Real.sin (2*(Real.pi/6+z)))
    else (-Real.cos (2*(Real.pi/6+z)),-Real.sin (2*(Real.pi/6+z))) := by simp [normVertex,ph,tr]
lemma normalized_triangle {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) (x y : ℝ) :
    (2*Real.sin u^2-1≤x ∧ Real.sin u*x+Real.cos u*y≤Real.sin u ∧
     Real.sin u*x-Real.cos u*y≤Real.sin u) ↔
    ∃ a b d : ℝ, 0≤a ∧ 0≤b ∧ 0≤d ∧ a+b+d=1 ∧
      x=a+(b+d)*(-Real.cos (2*u)) ∧ y=(b-d)*Real.sin (2*u) := by
  rw [Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]
  have hs := sin_bounds hu hu'
  have hc := cos_pos_range hu hu'
  rw [show -(1-2*Real.sin u^2)=2*Real.sin u^2-1 by ring]
  exact halfspaces hs.1 hc (Real.sin_sq_add_cos_sq u) (x:=x) (y:=y)
lemma contact_unique {u : ℝ} (hu : 0<u) (hu' : u<Real.pi/2) (x y r : ℝ) :
    TangentData (Real.sin u) (Real.cos u) x y r ↔ x=uu u ∧ y=0 ∧ r=rr u := by
  have hs := sin_bounds hu hu'
  exact incircle_unique hs.1 hs.2 (cos_pos_range hu hu')
lemma step_contact {z : ℝ} (hz : Good z) (n : ℕ) (i : Fin 3) :
    touch z n i=vertex z (n+1) i := by
  have hcos : Real.cos (2*ph z (n+1))=Real.sin (ph z n) := by
    rw [ph_succ,show 2*((Real.pi/2-ph z n)/2)=Real.pi/2-ph z n by ring,Real.cos_pi_div_two_sub]
  have hsin : Real.sin (2*ph z (n+1))=Real.cos (ph z n) := by
    rw [ph_succ,show 2*((Real.pi/2-ph z n)/2)=Real.pi/2-ph z n by ring,Real.sin_pi_div_two_sub]
  unfold touch vertex transform normVertex normContact
  rw [ctr_succ,rad_succ hz,hcos,hsin,pow_succ]
  fin_cases i <;> apply Prod.ext <;> simp [inc,rr,uu] <;> ring
lemma vertex_initial {z : ℝ} (hz : Good z) (i : Fin 3) : vertex z 0 i=normVertex (ph z 0) i := by
  simp [vertex,transform,ctr,rad_zero hz]
end
end Synge
