import Phase
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Push

namespace ASR
open Finset Complex
open scoped ComplexConjugate

noncomputable def zTurn (w : Plane) : ℝ := (2*Real.pi-5*w.1-4*w.2)/2
noncomputable def turn (w : Plane) (n : ℕ) : ℝ :=
  if n%11=0 ∨ n%11=1 ∨ n%11=3 ∨ n%11=7 ∨ n%11=8 then w.1
  else if n%11=2 ∨ n%11=5 ∨ n%11=9 ∨ n%11=10 then w.2 else zTurn w
noncomputable def theta (w : Plane) : ℕ → ℝ
  | 0 => 0
  | n+1 => theta w n + turn w n

theorem box_turns (w : Plane) (hw : ‖w-center‖≤rho) :
    0.13<w.2 ∧ w.2<0.14 ∧ 0.58<zTurn w ∧ zTurn w<0.60 ∧
    0.91<w.1 ∧ w.1<0.92 ∧ w.1<Real.pi := by
  obtain ⟨h1,h2⟩ := (norm_le_iff _ _).mp hw
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  norm_num [center,rho] at h1' h2'
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (try unfold zTurn) <;>
    linarith [Real.pi_gt_d4,Real.pi_lt_d4,h1'.1,h1'.2,h2'.1,h2'.2]

theorem turn_pos (w : Plane) (hw : ‖w-center‖≤rho) (n : ℕ) :
    0<turn w n ∧ turn w n<Real.pi := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := box_turns w hw
  unfold turn
  split_ifs <;> constructor <;> linarith [Real.pi_gt_three]

theorem turn_period (w : Plane) (n : ℕ) : turn w (n+11)=turn w n := by
  have h : (n+11)%11=n%11 := by omega
  simp only [turn,h]
theorem theta_period (w : Plane) (n : ℕ) : theta w (n+11)=theta w n+2*Real.pi := by
  induction n with
  | zero => norm_num [theta,turn,zTurn]; ring
  | succ n ih =>
    change theta w (n+11)+turn w (n+11)=theta w n+turn w n+2*Real.pi
    rw [turn_period,ih]
    ring
theorem theta_mono (w : Plane) (hw : ‖w-center‖≤rho) : StrictMono (theta w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [theta]
  linarith [(turn_pos w hw n).1]

noncomputable def unit (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)
theorem unit_add (a b : ℝ) : unit (a+b)=unit a*unit b := by
  simp [unit,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem unit_zero : unit 0=1 := by simp [unit]
theorem unit_pi : unit Real.pi= -1 := by exact Complex.exp_pi_mul_I
theorem unit_two_pi : unit (2*Real.pi)=1 := by
  simpa [unit] using Complex.exp_two_pi_mul_I
theorem unit_norm (t : ℝ) : ‖unit t‖=1 := Complex.norm_exp_ofReal_mul_I t
theorem unit_re (t : ℝ) : (unit t).re=Real.cos t := Complex.exp_ofReal_mul_I_re t
theorem unit_im (t : ℝ) : (unit t).im=Real.sin t := Complex.exp_ofReal_mul_I_im t
theorem unit_conj (t : ℝ) : conj (unit t)=unit (-t) := by
  simp [unit,←Complex.exp_conj,Complex.ofReal_neg,neg_mul,mul_neg]
noncomputable def edge (w : Plane) (n : ℕ) : ℂ := unit (theta w n)
theorem edge_period (w : Plane) (n : ℕ) : edge w (n+11)=edge w n := by
  simp only [edge,theta_period,unit_add,unit_two_pi,mul_one]
theorem edge_norm (w : Plane) (n : ℕ) : ‖edge w n‖=1 := unit_norm _
theorem edge_turn (w : Plane) (n : ℕ) : edge w (n+1)=edge w n*unit (turn w n) := by
  rw [edge,theta,unit_add]; rfl

theorem edge0 (w : Plane) : edge w 0 = unit (phase (0) (0) w) := by
  have h : theta w 0=phase (0) (0) w+0*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_zero]
theorem edge1 (w : Plane) : edge w 1 = unit (phase (2) (0) w) := by
  have h : theta w 1=phase (2) (0) w+0*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_zero]
theorem edge2 (w : Plane) : edge w 2 = unit (phase (4) (0) w) := by
  have h : theta w 2=phase (4) (0) w+0*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_zero]
theorem edge3 (w : Plane) : edge w 3 = unit (phase (4) (2) w) := by
  have h : theta w 3=phase (4) (2) w+0*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_zero]
theorem edge4 (w : Plane) : edge w 4 = unit (phase (6) (2) w) := by
  have h : theta w 4=phase (6) (2) w+0*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_zero]
theorem edge5 (w : Plane) : edge w 5 = -unit (phase (1) (-2) w) := by
  have h : theta w 5=phase (1) (-2) w+1*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_pi]
theorem edge6 (w : Plane) : edge w 6 = -unit (phase (1) (0) w) := by
  have h : theta w 6=phase (1) (0) w+1*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_pi]
theorem edge7 (w : Plane) : edge w 7 = unit (phase (-4) (-4) w) := by
  have h : theta w 7=phase (-4) (-4) w+2*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_two_pi]
theorem edge8 (w : Plane) : edge w 8 = unit (phase (-2) (-4) w) := by
  have h : theta w 8=phase (-2) (-4) w+2*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_two_pi]
theorem edge9 (w : Plane) : edge w 9 = unit (phase (0) (-4) w) := by
  have h : theta w 9=phase (0) (-4) w+2*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_two_pi]
theorem edge10 (w : Plane) : edge w 10 = unit (phase (0) (-2) w) := by
  have h : theta w 10=phase (0) (-2) w+2*Real.pi := by norm_num [theta,turn,zTurn,phase] <;> ring
  rw [edge,h,unit_add]
  simp [unit_two_pi]
theorem edge_closed (w : Plane) (hw : F w=0) :
    ∑ i ∈ range 11, edge w i=0 := by
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  change F1 w=0 at h1
  change F2 w=0 at h2
  apply Complex.ext
  · simp only [sum_range_succ,range_zero,sum_empty,zero_add,edge0,edge1,edge2,edge3,edge4,edge5,edge6,edge7,edge8,edge9,edge10,
      add_re,neg_re,zero_re,unit_re]
    dsimp [F1] at h1
    linarith only [h1]
  · simp only [sum_range_succ,range_zero,sum_empty,zero_add,edge0,edge1,edge2,edge3,edge4,edge5,edge6,edge7,edge8,edge9,edge10,
      add_im,neg_im,zero_im,unit_im]
    dsimp [F2] at h2
    linarith only [h2]

noncomputable def zeta : ℂ := unit (2*Real.pi/11)
theorem unit_nsmul (n : ℕ) (t : ℝ) : unit (n*t) = unit t^n := by
  unfold unit
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem zeta_power : zeta^11=1 := by
  rw [zeta,←unit_nsmul]
  convert unit_two_pi using 1
  push_cast
  ring
theorem zeta_norm : ‖zeta‖=1 := unit_norm _
theorem zeta_ne : zeta≠1 := by
  intro h
  have hi := congrArg Complex.im h
  rw [zeta,unit_im,one_im] at hi
  have hpos : 0<Real.sin (2*Real.pi/11) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

end ASR
