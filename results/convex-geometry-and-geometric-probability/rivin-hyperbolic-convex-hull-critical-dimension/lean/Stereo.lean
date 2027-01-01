import Boundary
import Solid
import Mathlib.Analysis.Real.Sqrt

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

lemma sq_smul {m:ℕ} (a:ℝ) (x:V m) : sq (a • x)=a^2*sq x:=by
  unfold sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (a*x i)^2=a^2*(x i)^2
  ring
lemma sqX_smul {m:ℕ} (a:ℝ) (x:X m) : sqX (a • x)=a^2*sqX x:=by
  unfold sqX
  change sq (a • x.1)+sq (a • x.2)=_
  rw [sq_smul,sq_smul]
  ring
lemma dotV_smul {m:ℕ} (a b:ℝ) (x y:V m) : dotV (a • x) (b • y)=a*b*dotV x y:=by
  unfold dotV
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (a*x i)*(b*y i)=_
  ring
lemma dot_smul {m:ℕ} (a b:ℝ) (x y:X m) : dot (a • x) (b • y)=a*b*dot x y:=by
  unfold dot
  change dotV (a • x.1) (b • y.1)+dotV (a • x.2) (b • y.2)=_
  rw [dotV_smul,dotV_smul]
  ring

def sphereSq {m:ℕ} (p:H m) : ℝ := sqX p.1+p.2^2
def sphereDistSq {m:ℕ} (p q:H m) : ℝ := sd p.1 q.1+(p.2-q.2)^2
def idealSphere (m:ℕ) : Set (H m) := {p | sphereSq p=1}
def north (m:ℕ) : H m := (0,1)
noncomputable def stereo {m:ℕ} (x:X m) : H m :=
  ((2/(1+sqX x)) • x,(sqX x-1)/(1+sqX x))
noncomputable def unstereo {m:ℕ} (p:H m) : X m := (1/(1-p.2)) • p.1

lemma stereo_den_pos {m:ℕ} (x:X m) : 0<1+sqX x:=by linarith [sqX_nonneg x]
lemma north_sphere (m:ℕ) : north m∈idealSphere m:=by
  simp [north,idealSphere,sphereSq,sqX_zero]
theorem stereo_sphere {m:ℕ} (x:X m) : stereo x∈idealSphere m:=by
  change sqX ((2/(1+sqX x)) • x)+((sqX x-1)/(1+sqX x))^2=1
  rw [sqX_smul]
  field_simp [(stereo_den_pos x).ne']
  ring
lemma stereo_ne_north {m:ℕ} (x:X m) : stereo x≠north m:=by
  intro h
  have H:=congrArg Prod.snd h
  change (sqX x-1)/(1+sqX x)=1 at H
  have h' := (div_eq_iff (stereo_den_pos x).ne').mp H
  linarith
lemma unstereo_stereo {m:ℕ} (x:X m) : unstereo (stereo x)=x:=by
  unfold unstereo stereo
  rw [smul_smul]
  have H: (1/(1-(sqX x-1)/(1+sqX x)))*(2/(1+sqX x))=1:=by
    field_simp [(stereo_den_pos x).ne']
    rw [show 1+sqX x-(sqX x-1)=2 by ring]
    norm_num
  rw [H,one_smul]

theorem stereo_sd {m:ℕ} (x y:X m) :
    sphereDistSq (stereo x) (stereo y)=
      4*sd x y/((1+sqX x)*(1+sqX y)):=by
  unfold sphereDistSq stereo
  rw [sd_expand,sqX_smul,sqX_smul,dot_smul,sd_expand]
  field_simp [(stereo_den_pos x).ne',(stereo_den_pos y).ne']
  ring

lemma continuous_sq {m:ℕ} : Continuous (sq (m:=m)):=by unfold sq; fun_prop
lemma continuous_sqX {m:ℕ} : Continuous (sqX (m:=m)):=by
  exact (continuous_sq.comp continuous_fst).add (continuous_sq.comp continuous_snd)
theorem continuous_stereo {m:ℕ} : Continuous (stereo (m:=m)):=by
  unfold stereo
  have H:Continuous (fun x:X m=>1+sqX x):=continuous_const.add continuous_sqX
  have h:∀ x:X m,1+sqX x≠0:=fun x=>(stereo_den_pos x).ne'
  exact ((continuous_const.div H h).smul continuous_id).prodMk ((continuous_sqX.sub continuous_const).div H h)

lemma dist_sq_le_sd {m:ℕ} (x y:X m) : (dist x y)^2≤sd x y:=by
  have H:=dist_le_of_sd (a:=x) (b:=y) (Real.sqrt_nonneg (sd x y))
    (by rw [Real.sq_sqrt (sd_nonneg x y)])
  have H2:=pow_le_pow_left₀ dist_nonneg H 2
  rwa [Real.sq_sqrt (sd_nonneg x y)] at H2

lemma coord_abs_left {m:ℕ} (x y:X m) (i:Fin m) : |x.1 i-y.1 i|≤dist x y:=by
  rw [←Real.dist_eq,Prod.dist_eq]
  exact (dist_le_pi_dist _ _ i).trans (le_max_left _ _)
lemma coord_abs_right {m:ℕ} (x y:X m) (i:Fin m) : |x.2 i-y.2 i|≤dist x y:=by
  rw [←Real.dist_eq,Prod.dist_eq]
  exact (dist_le_pi_dist _ _ i).trans (le_max_right _ _)
lemma sd_le_dist_sq {m:ℕ} (x y:X m) : sd x y≤(2*(m:ℝ))*(dist x y)^2:=by
  have H1:(∑ i:Fin m,(x.1 i-y.1 i)^2)≤∑ _i:Fin m,(dist x y)^2:=by
    apply Finset.sum_le_sum
    intro i hi
    have H:=pow_le_pow_left₀ (abs_nonneg _) (coord_abs_left x y i) 2
    rwa [sq_abs] at H
  have H2:(∑ i:Fin m,(x.2 i-y.2 i)^2)≤∑ _i:Fin m,(dist x y)^2:=by
    apply Finset.sum_le_sum
    intro i hi
    have H:=pow_le_pow_left₀ (abs_nonneg _) (coord_abs_right x y i) 2
    rwa [sq_abs] at H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H1 H2
  change (∑ i:Fin m,(x.1 i-y.1 i)^2)+(∑ i:Fin m,(x.2 i-y.2 i)^2)≤_
  linarith

lemma sphereDist_nonneg {m:ℕ} (p q:H m) : 0≤sphereDistSq p q:=
  add_nonneg (sd_nonneg _ _) (_root_.sq_nonneg _)
lemma sphere_dist_lower {m:ℕ} (p q:H m) : (dist p q)^2≤sphereDistSq p q:=by
  rw [Prod.dist_eq]
  unfold sphereDistSq
  by_cases hh:dist p.1 q.1≤dist p.2 q.2
  · rw [max_eq_right hh,Real.dist_eq,sq_abs]
    linarith [sd_nonneg p.1 q.1]
  · have H:dist p.2 q.2≤dist p.1 q.1:=by linarith
    rw [max_eq_left H]
    linarith [dist_sq_le_sd p.1 q.1,_root_.sq_nonneg (p.2-q.2)]
lemma sphere_dist_upper {m:ℕ} (p q:H m) : sphereDistSq p q≤(2*(m:ℝ)+1)*(dist p q)^2:=by
  have H1:(dist p.1 q.1)^2≤(dist p q)^2:=pow_le_pow_left₀ dist_nonneg (by rw [Prod.dist_eq];exact le_max_left _ _) 2
  have H2:(p.2-q.2)^2≤(dist p q)^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) (show |p.2-q.2|≤dist p q by rw [←Real.dist_eq,Prod.dist_eq];exact le_max_right _ _) 2
    rwa [sq_abs] at H
  have H3:=mul_le_mul_of_nonneg_left H1 (by positivity : 0≤2*(m:ℝ))
  unfold sphereDistSq
  linarith [sd_le_dist_sq p.1 q.1]

def unitBoxX (m:ℕ) : Set (X m) := {x | ∀ i,|x.1 i|≤1 ∧ |x.2 i|≤1}
lemma unitBox_sq_bound {m:ℕ} {x:X m} (hx:x∈unitBoxX m) : sqX x≤2*(m:ℝ):=by
  have H1:sq x.1≤∑ _i:Fin m,(1:ℝ):=by
    unfold sq
    apply Finset.sum_le_sum
    intro i hi
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hx i).1 2
    rwa [sq_abs,one_pow] at H
  have H2:sq x.2≤∑ _i:Fin m,(1:ℝ):=by
    unfold sq
    apply Finset.sum_le_sum
    intro i hi
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hx i).2 2
    rwa [sq_abs,one_pow] at H
  unfold sqX
  have HH:=add_le_add H1 H2
  simp at HH
  linarith

/-- Stereographic maps are bi-Lipschitz on the bounded coordinate
    box. The next two inequalities are explicit from the exact
    Euclidean squared chord formula and finite-dimensional norm bounds. -/
theorem stereo_lipschitz_bound {m:ℕ} {x y:X m} (_hx:x∈unitBoxX m) (_hy:y∈unitBoxX m) :
    dist (stereo x) (stereo y)≤(4*((m:ℝ)+1))*dist x y:=by
  let D:ℝ:=(1+sqX x)*(1+sqX y)
  have hD:0<D:=mul_pos (stereo_den_pos x) (stereo_den_pos y)
  have hD1:1≤D:=by
    unfold D
    nlinarith [sqX_nonneg x,sqX_nonneg y,mul_nonneg (sqX_nonneg x) (sqX_nonneg y)]
  have he:sphereDistSq (stereo x) (stereo y)=4*sd x y/D:=stereo_sd x y
  have H: sphereDistSq (stereo x) (stereo y)≤4*sd x y:=by
    rw [he]
    exact (div_le_iff₀ hD).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hD1) (sd_nonneg x y)])
  have H1: (dist (stereo x) (stereo y))^2≤4*((2*(m:ℝ))*(dist x y)^2):=
    (sphere_dist_lower _ _).trans (H.trans (mul_le_mul_of_nonneg_left (sd_le_dist_sq x y) (by norm_num)))
  have Hc:4*(2*(m:ℝ))≤(4*((m:ℝ)+1))^2:=by nlinarith
  have H2:(dist (stereo x) (stereo y))^2≤((4*((m:ℝ)+1))*dist x y)^2:=by
    rw [mul_pow]
    exact H1.trans (by nlinarith [mul_le_mul_of_nonneg_right Hc (_root_.sq_nonneg (dist x y))])
  simpa [abs_of_nonneg dist_nonneg] using coord_bound (by positivity) H2

theorem stereo_inverse_bound {m:ℕ} {x y:X m} (hx:x∈unitBoxX m) (hy:y∈unitBoxX m) :
    dist x y≤(2*(m:ℝ)+1)^2*dist (stereo x) (stereo y):=by
  let C:ℝ:=2*(m:ℝ)+1
  let D:ℝ:=(1+sqX x)*(1+sqX y)
  let d:ℝ:=dist (stereo x) (stereo y)
  have hC:1≤C:=by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hD:0<D:=mul_pos (stereo_den_pos x) (stereo_den_pos y)
  have hD2:D≤C^2:=by
    unfold D C
    rw [pow_two]
    apply mul_le_mul <;> linarith [unitBox_sq_bound hx,unitBox_sq_bound hy,sqX_nonneg x,sqX_nonneg y]
  have he:sphereDistSq (stereo x) (stereo y)=4*sd x y/D:=stereo_sd x y
  have H:4*sd x y=sphereDistSq (stereo x) (stereo y)*D:=((eq_div_iff hD.ne').mp he).symm
  have H0:sd x y≤sphereDistSq (stereo x) (stereo y)*D:=by linarith [sd_nonneg x y]
  have H1:sd x y≤(C*d^2)*C^2:=
    H0.trans (mul_le_mul (sphere_dist_upper _ _) hD2 hD.le (by positivity))
  have Hc:(C^3:ℝ)≤C^4:=by
    rw [show (4:ℕ)=3+1 by decide,pow_add,pow_one]
    exact le_mul_of_one_le_right (by positivity) hC
  have H2:(dist x y)^2≤(C^2*d)^2:=by
    apply (dist_sq_le_sd x y).trans
    apply H1.trans
    have HH:=mul_le_mul_of_nonneg_right Hc (_root_.sq_nonneg d)
    nlinarith only [HH]
  have Hpos:0≤C^2*d:=mul_nonneg (by positivity) dist_nonneg
  exact (by simpa [C,d,abs_of_nonneg dist_nonneg] using coord_bound Hpos H2)

end RH
