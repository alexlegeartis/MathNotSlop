import Edges
import SupportLine

namespace ASR
open Finset Complex
open scoped ComplexConjugate

noncomputable def vertex (w : Plane) (n : ℕ) : ℂ := ∑ k ∈ range n, edge w k
theorem vertex_succ (w : Plane) (n : ℕ) : vertex w (n+1)=vertex w n+edge w n := by
  simp only [vertex,sum_range_succ]
theorem vertex_add (w : Plane) (i q : ℕ) :
    vertex w (i+q)=vertex w i+∑ k ∈ range q, edge w (i+k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i+(q+1)=i+q+1 by omega,vertex_succ,ih,sum_range_succ]
    ring
theorem vertex_period (w : Plane) (h : F w=0) (n : ℕ) :
    vertex w (n+11)=vertex w n := by
  induction n with
  | zero => simpa [vertex] using edge_closed w h
  | succ n ih =>
    calc
      vertex w (n+1+11) = vertex w (n+11)+edge w (n+11) := by
        rw [show n+1+11=n+11+1 by omega,vertex_succ]
      _ = vertex w n+edge w n := by rw [ih,edge_period]
      _ = vertex w (n+1) := (vertex_succ w n).symm
theorem edge_sum (w : Plane) (h : F w=0) (n : ℕ) :
    ∑ k ∈ range 11, edge w (n+k)=0 := by
  have H := vertex_add w n 11
  rw [vertex_period w h n] at H
  exact (add_eq_left.mp H.symm)

noncomputable def cross (z u : ℂ) : ℝ := (conj z*u).im
theorem cross_self (z : ℂ) : cross z z=0 := by
  rw [cross,←Complex.normSq_eq_conj_mul_self]
  simp
theorem cross_zero (z : ℂ) : cross z 0=0 := by simp [cross]
theorem cross_add (z a b : ℂ) : cross z (a+b)=cross z a+cross z b := by simp [cross,mul_add]
theorem cross_sum (z : ℂ) (s : Finset ℕ) (u : ℕ→ℂ) :
    cross z (∑ k ∈ s,u k)=∑ k ∈ s,cross z (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross_zero]
  | insert a s ha ih => simp [sum_insert ha,cross_add,ih]
theorem cross_edge (w : Plane) (i j : ℕ) :
    cross (edge w i) (edge w j)=Real.sin (theta w j-theta w i) := by
  rw [cross,edge,edge,unit_conj,←unit_add,unit_im]
  congr 1
  ring

theorem sin_nonpos_upper {a : ℝ} (h1 : Real.pi≤a) (h2 : a≤2*Real.pi) :
    Real.sin a≤0 := by
  rw [←Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

theorem support_cyclic (w : Plane) (hw : ‖w-center‖≤rho) (hf : F w=0)
    (i q : ℕ) (hql : 2≤q) (hqu : q≤10) :
    0<cross (edge w i) (vertex w (i+q)-vertex w i) := by
  let X : ℕ→ℝ := fun k ↦ cross (edge w i) (edge w (i+1+k))
  let a : ℕ→ℝ := fun k ↦ theta w (i+1+k)-theta w i
  have eqX (k : ℕ) : X k=Real.sin (a k) := cross_edge _ _ _
  have amono : StrictMono a := fun k l h ↦ sub_lt_sub_right (theta_mono w hw (by omega)) _
  have arange (k : ℕ) (hk:k<10) : 0<a k ∧ a k<2*Real.pi := by
    constructor
    · exact sub_pos.mpr (theta_mono w hw (by omega))
    · have h := theta_mono w hw (show i + 1 + k < i + 11 by omega)
      rw [theta_period] at h
      dsimp [a]; linarith
  have first : 0<X 0 := by
    rw [eqX]
    have h : a 0=turn w i := by simp [a,theta]
    rw [h]; exact Real.sin_pos_of_pos_of_lt_pi (turn_pos w hw i).1 (turn_pos w hw i).2
  have last : X (10-1)<0 := by
    have H : a 9=2*Real.pi-turn w (i+10) := by
      have hh := theta_period w i
      rw [show i+11=i+10+1 by omega,theta] at hh
      dsimp [a]
      rw [show i+1+9=i+10 by omega]
      linarith
    change X 9<0
    rw [eqX,H,show 2*Real.pi-turn w (i+10)=-turn w (i+10)+2*Real.pi by ring,
      Real.sin_add_two_pi,Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (turn_pos w hw _).1 (turn_pos w hw _).2)
  have signs : ∀ k l, k≤l → l<10 → X k<0 → X l≤0 := by
    intro k l hkl hl hneg
    rw [eqX] at hneg ⊢
    have hk : k<10 := lt_of_le_of_lt hkl hl
    have hp : Real.pi≤a k := by
      by_contra! h
      have := Real.sin_pos_of_pos_of_lt_pi (arange k hk).1 h
      linarith
    exact sin_nonpos_upper (hp.trans (amono.monotone hkl)) (arange l hl).2.le
  have closed : ∑ k ∈ range 10,X k=0 := by
    have h := congrArg (cross (edge w i)) (edge_sum w hf i)
    rw [cross_sum,cross_zero,sum_range_succ'] at h
    simpa [X,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,cross_self] using h
  have hp := prefix_left X 10 (q-1) (by omega) (by omega) first last signs closed
  have he : cross (edge w i) (vertex w (i+q)-vertex w i)= ∑ k ∈ range (q-1), X k := by
    rw [vertex_add,add_sub_cancel_left,cross_sum]
    conv_lhs => rw [show q=q-1+1 by omega,sum_range_succ']
    simp [X,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,cross_self]
  rw [he]; exact hp

def next (i : Fin 11) : Fin 11 := ⟨(i.val+1)%11,by omega⟩
noncomputable def vtx (w : Plane) (i : Fin 11) : ℂ := vertex w i.val
theorem geometric_edge (w : Plane) (hf : F w=0) (i : Fin 11) :
    vtx w (next i)-vtx w i=edge w i.val := by
  change vertex w ((i.val+1)%11)-vertex w i.val=_
  by_cases h : i.val+1<11
  · rw [Nat.mod_eq_of_lt h,vertex_succ,add_sub_cancel_left]
  · have hi : i.val+1=11 := by omega
    rw [hi]
    norm_num
    have hperiod := vertex_period w hf 0
    norm_num at hperiod
    calc
      vertex w 0-vertex w i.val=vertex w 11-vertex w i.val := by rw [hperiod]
      _=vertex w (i.val+1)-vertex w i.val := by rw [hi]
      _=edge w i.val := by rw [vertex_succ,add_sub_cancel_left]

theorem support_all (w : Plane) (hw : ‖w-center‖≤rho) (hf : F w=0)
    (i j : Fin 11) (hji : j≠i) (hjn : j≠next i) :
    0<cross (vtx w (next i)-vtx w i) (vtx w j-vtx w i) := by
  have hi : i.val<11 := i.isLt
  have hj : j.val<11 := j.isLt
  have h1 : j.val≠i.val := fun h ↦ hji (Fin.ext h)
  have h2 : j.val≠(i.val+1)%11 := fun h ↦ hjn (Fin.ext h)
  let q := (j.val+11-i.val)%11
  have hq : 2≤q ∧ q≤10 := by dsimp [q]; omega
  have hq' : i.val+q=j.val ∨ i.val+q=j.val+11 := by dsimp [q]; omega
  have H := support_cyclic w hw hf i.val q hq.1 hq.2
  have he : vertex w (i.val+q)=vertex w j.val := by
    rcases hq' with e|e
    · rw [e]
    · rw [e,vertex_period w hf]
  rw [he] at H
  rw [geometric_edge w hf]
  exact H

theorem vtx_inj (w : Plane) (hw : ‖w-center‖≤rho) (hf : F w=0) :
    Function.Injective (vtx w) := by
  intro i j h
  by_contra hne
  by_cases he : j=next i
  · have H := geometric_edge w hf i
    rw [←he,←h,sub_self] at H
    have hn := edge_norm w i.val
    rw [←H,norm_zero] at hn
    norm_num at hn
  · have H := support_all w hw hf i j (Ne.symm hne) he
    rw [←h,sub_self,cross_zero] at H
    exact (lt_irrefl _ H)

end ASR
