import Geometry
import Mathlib.Tactic.FinCases

namespace ASR
open Finset Complex

/-- A counterclockwise convex eleven-gon with oriented exterior turns.
    The strict supporting-line condition ensures strict convexity. -/
structure Polygon where
  vertex : Fin 11 → ℂ
  distinct : Function.Injective vertex
  left : ∀ i j, j≠i → j≠next i → 0<cross (vertex (next i)-vertex i) (vertex j-vertex i)
  length : Fin 11 → ℝ
  length_pos : ∀ i, 0<length i
  dir : Fin 11 → ℂ
  dir_norm : ∀ i, ‖dir i‖=1
  edge_eq : ∀ i, vertex (next i)-vertex i = (length i:ℂ)*dir i
  angle : Fin 11 → ℝ
  angle_bounds : ∀ i, 0<angle i ∧ angle i<Real.pi
  direction_turn : ∀ i, dir (next i)=dir i*unit (angle i)

def label (n : ℕ) : Fin 3 :=
  if n%11=0 ∨ n%11=1 ∨ n%11=3 ∨ n%11=7 ∨ n%11=8 then 0
  else if n%11=2 ∨ n%11=5 ∨ n%11=9 ∨ n%11=10 then 1 else 2
def palette (a b c : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then a else if i=1 then b else c

theorem turn_palette (w : Plane) (n : ℕ) :
    turn w n=palette w.1 w.2 (zTurn w) (label n) := by
  unfold turn label
  split_ifs <;> simp [palette,show (1:Fin 3)≠0 by decide,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem palette_inj (w : Plane) (hw : ‖w-center‖≤rho) :
    Function.Injective (palette w.1 w.2 (zTurn w)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := box_turns w hw
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [palette] at h ⊢ <;> linarith

theorem total_turns (w : Plane) : ∑ i : Fin 11, turn w i.val=2*Real.pi := by
  norm_num [Fin.sum_univ_succ,turn,zTurn] <;> ring

noncomputable def polygon (w : Plane) (hw : ‖w-center‖≤rho) (hf : F w=0) : Polygon where
  vertex := vtx w
  distinct := vtx_inj w hw hf
  left := support_all w hw hf
  length := fun _ ↦ 1
  length_pos := fun _ ↦ by norm_num
  dir := fun i ↦ edge w i.val
  dir_norm := fun i ↦ edge_norm w i.val
  edge_eq := fun i ↦ by simpa using geometric_edge w hf i
  angle := fun i ↦ turn w i.val
  angle_bounds := fun i ↦ turn_pos w hw i.val
  direction_turn := by
    intro i
    change edge w ((i.val+1)%11)=edge w i.val*unit (turn w i.val)
    rw [←edge_turn]
    by_cases h : i.val+1<11
    · rw [Nat.mod_eq_of_lt h]
    · have h' : i.val+1=11 := by omega
      rw [h']; norm_num
      simpa using (edge_period w 0).symm

theorem equilateral_pattern (w : Plane) (hw : ‖w-center‖≤rho) (hf : F w=0) :
    (∀ i : Fin 11, (polygon w hw hf).length i=1) ∧
    ∀ i j : Fin 11, (polygon w hw hf).angle i=(polygon w hw hf).angle j ↔ label i.val=label j.val := by
  refine ⟨fun _ ↦ rfl,?_⟩
  intro i j
  change turn w i.val=turn w j.val ↔ _
  rw [turn_palette,turn_palette]
  exact (palette_inj w hw).eq_iff

theorem next_bijective : Function.Bijective next := by
  constructor
  · intro i j h
    have hh := congrArg Fin.val h
    change (i.val+1)%11=(j.val+1)%11 at hh
    apply Fin.ext
    have := i.isLt; have := j.isLt
    omega
  · intro j
    refine ⟨⟨(j.val+10)%11,by omega⟩,?_⟩
    apply Fin.ext
    change ((j.val+10)%11+1)%11=j.val
    have := j.isLt
    omega

theorem sum_edges_zero (P : Polygon) :
    ∑ i : Fin 11, (P.length i:ℂ)*P.dir i=0 := by
  simp_rw [←P.edge_eq]
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (next_bijective.sum_comp P.vertex)

theorem equal_dir (P : Polygon) (t : ℝ) (ht : ∀ i, P.angle i=t) :
    ∀ i : Fin 11, P.dir i=P.dir 0*(unit t)^i.val := by
  have h0 : P.dir (0:Fin 11)=P.dir 0*(unit t)^(0:ℕ) := by simp
  have h1 : P.dir (1:Fin 11)=P.dir 0*(unit t)^(1:ℕ) := by
    have H := P.direction_turn (0:Fin 11)
    change P.dir (1:Fin 11)=P.dir (0:Fin 11)*unit (P.angle (0:Fin 11)) at H
    rw [ht,h0,mul_assoc,←pow_succ] at H
    exact H
  have h2 : P.dir (2:Fin 11)=P.dir 0*(unit t)^(2:ℕ) := by
    have H := P.direction_turn (1:Fin 11)
    change P.dir (2:Fin 11)=P.dir (1:Fin 11)*unit (P.angle (1:Fin 11)) at H
    rw [ht,h1,mul_assoc,←pow_succ] at H
    exact H
  have h3 : P.dir (3:Fin 11)=P.dir 0*(unit t)^(3:ℕ) := by
    have H := P.direction_turn (2:Fin 11)
    change P.dir (3:Fin 11)=P.dir (2:Fin 11)*unit (P.angle (2:Fin 11)) at H
    rw [ht,h2,mul_assoc,←pow_succ] at H
    exact H
  have h4 : P.dir (4:Fin 11)=P.dir 0*(unit t)^(4:ℕ) := by
    have H := P.direction_turn (3:Fin 11)
    change P.dir (4:Fin 11)=P.dir (3:Fin 11)*unit (P.angle (3:Fin 11)) at H
    rw [ht,h3,mul_assoc,←pow_succ] at H
    exact H
  have h5 : P.dir (5:Fin 11)=P.dir 0*(unit t)^(5:ℕ) := by
    have H := P.direction_turn (4:Fin 11)
    change P.dir (5:Fin 11)=P.dir (4:Fin 11)*unit (P.angle (4:Fin 11)) at H
    rw [ht,h4,mul_assoc,←pow_succ] at H
    exact H
  have h6 : P.dir (6:Fin 11)=P.dir 0*(unit t)^(6:ℕ) := by
    have H := P.direction_turn (5:Fin 11)
    change P.dir (6:Fin 11)=P.dir (5:Fin 11)*unit (P.angle (5:Fin 11)) at H
    rw [ht,h5,mul_assoc,←pow_succ] at H
    exact H
  have h7 : P.dir (7:Fin 11)=P.dir 0*(unit t)^(7:ℕ) := by
    have H := P.direction_turn (6:Fin 11)
    change P.dir (7:Fin 11)=P.dir (6:Fin 11)*unit (P.angle (6:Fin 11)) at H
    rw [ht,h6,mul_assoc,←pow_succ] at H
    exact H
  have h8 : P.dir (8:Fin 11)=P.dir 0*(unit t)^(8:ℕ) := by
    have H := P.direction_turn (7:Fin 11)
    change P.dir (8:Fin 11)=P.dir (7:Fin 11)*unit (P.angle (7:Fin 11)) at H
    rw [ht,h7,mul_assoc,←pow_succ] at H
    exact H
  have h9 : P.dir (9:Fin 11)=P.dir 0*(unit t)^(9:ℕ) := by
    have H := P.direction_turn (8:Fin 11)
    change P.dir (9:Fin 11)=P.dir (8:Fin 11)*unit (P.angle (8:Fin 11)) at H
    rw [ht,h8,mul_assoc,←pow_succ] at H
    exact H
  have h10 : P.dir (10:Fin 11)=P.dir 0*(unit t)^(10:ℕ) := by
    have H := P.direction_turn (9:Fin 11)
    change P.dir (10:Fin 11)=P.dir (9:Fin 11)*unit (P.angle (9:Fin 11)) at H
    rw [ht,h9,mul_assoc,←pow_succ] at H
    exact H
  intro i
  fin_cases i <;> assumption

theorem root_data (P : Polygon) (t : ℝ) (ht : ∀ i, P.angle i=t) :
    (unit t)^11=1 ∧ ‖unit t‖=1 ∧ unit t≠1 := by
  have H := P.direction_turn (10:Fin 11)
  change P.dir (0:Fin 11)=P.dir (10:Fin 11)*unit (P.angle 10) at H
  rw [ht,equal_dir P t ht (10:Fin 11),mul_assoc,←pow_succ] at H
  have h0 : P.dir 0≠0 := by
    intro e
    have hn := P.dir_norm 0
    rw [e,norm_zero] at hn
    norm_num at hn
  have he : (unit t)^11=1 := by
    apply mul_left_cancel₀ h0
    simpa using H.symm
  have hb := P.angle_bounds 0
  rw [ht] at hb
  refine ⟨he,unit_norm t,?_⟩
  intro e
  have h := congrArg Complex.im e
  rw [unit_im,one_im] at h
  linarith [Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2]

theorem weighted_zero (P : Polygon) (t : ℝ) (ht : ∀ i, P.angle i=t) :
    ∑ i : Fin 11, (P.length i:ℂ)*(unit t)^i.val=0 := by
  have H := sum_edges_zero P
  have h : P.dir 0*(∑ i : Fin 11,(P.length i:ℂ)*(unit t)^i.val)=0 := by
    calc
      _ = ∑ i : Fin 11,(P.length i:ℂ)*P.dir i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [equal_dir P t ht i]
        ring
      _ = 0 := H
  have hd : P.dir 0≠0 := by
    intro e
    have hn := P.dir_norm 0
    rw [e,norm_zero] at hn
    norm_num at hn
  exact (mul_eq_zero.mp h).resolve_left hd
end ASR
