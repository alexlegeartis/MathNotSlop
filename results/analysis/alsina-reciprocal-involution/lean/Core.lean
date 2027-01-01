import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
-- Real-wide extension is irrelevant; all original arguments are strictly positive.
def Eqn (f : ℝ→ℝ) : Prop :=
  ∀ x y, 0<x → 0<y →
    f (x+y)+f (f x+f y)=f (f (x+f y)+f (f x+y))
structure Sol (f : ℝ→ℝ) : Prop where
  pos : ∀ x,0<x→0<f x
  anti : ∀ x y,0<x→x≤y→f y≤f x
  inv : ∀ x,0<x→f (f x)=x
  cont : ContinuousOn f (Ioi 0)
  eqn : Eqn f

lemma Sol.strict {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hxy : x<y) : f y<f x := by
  apply lt_of_le_of_ne (S.anti x y hx hxy.le)
  intro h
  have H := congrArg f h
  rw [S.inv y (hx.trans hxy),S.inv x hx] at H
  exact hxy.ne H.symm

lemma Sol.unique_fixed {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (fx : f x=x) (fy : f y=y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have H := S.strict hx h; linarith
  · exact h
  · have H := S.strict hy h; linarith

lemma Sol.fixed_exists {f} (S : Sol f) : ∃ a : ℝ, 0<a ∧ f a=a := by
  let x := min 1 (f 1)
  let y := max 1 (f 1)
  have h1 : 0<f 1 := S.pos 1 zero_lt_one
  have hx : 0<x := lt_min zero_lt_one h1
  have hxy : x≤y := (min_le_left ..).trans (le_max_left ..)
  have hf1 : f (f 1)=1 := S.inv 1 zero_lt_one
  have Hx : x≤f x := by
    rcases le_total (1:ℝ) (f 1) with h|h
    · simp [x,min_eq_left h,h]
    · simp [x,min_eq_right h,hf1,h]
  have Hy : f y≤y := by
    rcases le_total (1:ℝ) (f 1) with h|h
    · simp [y,max_eq_right h,hf1,h]
    · simp [y,max_eq_left h,h]
  have Hcont : ContinuousOn (fun t => f t-t) (Icc x y) :=
    (S.cont.mono (fun _ hz => hx.trans_le hz.1)).sub continuousOn_id
  have H := intermediate_value_Icc' hxy Hcont (show (0:ℝ)∈Icc (f y-y) (f x-x) from ⟨by linarith,by linarith⟩)
  obtain ⟨a,ha,ha'⟩ := H
  exact ⟨a,hx.trans_le ha.1,by linarith⟩

def norm (f : ℝ→ℝ) (a : ℝ) (x : ℝ) : ℝ := f (a*x)/a
lemma norm_sol {f} (S : Sol f) {a : ℝ} (ha : 0<a) : Sol (norm f a) := by
  have cancel (t : ℝ) : a*(f t/a)=f t := by field_simp
  have Hnorm (t : ℝ) : a*norm f a t=f (a*t) := cancel _
  refine ⟨fun x hx => div_pos (S.pos _ (mul_pos ha hx)) ha,?_,?_,?_,?_⟩
  · intro x y hx hxy; exact div_le_div_of_nonneg_right (S.anti _ _ (mul_pos ha hx) (mul_le_mul_of_nonneg_left hxy ha.le)) ha.le
  · intro x hx
    unfold norm
    rw [cancel,S.inv _ (mul_pos ha hx)]
    field_simp
  · unfold norm
    exact (S.cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos ha hx)).div continuousOn_const (fun _ _ => ha.ne')
  · intro x y hx hy
    have H := S.eqn (a*x) (a*y) (mul_pos ha hx) (mul_pos ha hy)
    unfold norm
    simp only [mul_add,cancel]
    rw [←add_div,H]
lemma norm_fixed {f} {a : ℝ} (ha : 0<a) (h : f a=a) : norm f a 1=1 := by simp [norm,h,ha.ne']

def d (f : ℝ→ℝ) (y c : ℝ) := y-f (f y+c)
def z (f : ℝ→ℝ) (x y : ℝ) := f (f x+y)
def D (f : ℝ→ℝ) (y x : ℝ) := f (x+y)-f x

lemma Sol.d_pos {f} (S : Sol f) {y c : ℝ} (hy : 0<y) (hc : 0<c) : 0<d f y c := by
  unfold d
  have H := S.strict (S.pos y hy) (show f y<f y+c by linarith)
  rw [S.inv y hy] at H
  linarith
lemma Sol.d_lt {f} (S : Sol f) {y c : ℝ} (hy : 0<y) (hc : 0≤c) : d f y c<y := by
  unfold d
  linarith [S.pos (f y+c) (by linarith [S.pos y hy])]
lemma Sol.d_mono {f} (S : Sol f) {y c c' : ℝ} (hy : 0<y) (hc : 0≤c) (hcc : c≤c') : d f y c≤d f y c' := by
  unfold d
  linarith [S.anti (f y+c) (f y+c') (by linarith [S.pos y hy]) (by linarith)]
lemma Sol.z_pos {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<z f x y := by unfold z; exact S.pos _ (add_pos (S.pos x hx) hy)
lemma Sol.z_lt {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) : z f x y<x := by
  have H := S.strict (S.pos x hx) (show f x<f x+y by linarith)
  simpa [z,S.inv x hx] using H
lemma Sol.f_z {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) : f (z f x y)=f x+y :=
  S.inv _ (add_pos (S.pos x hx) hy)
lemma Sol.key {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    D f y x-D f y (z f x y)=d f y (f x)+f (z f x y+y-d f y x)-f (z f x y+y) := by
  have H := S.eqn x y hx hy
  have H' := S.f_z hx hy
  have A : z f x y+y-d f y x=z f x y+ f (x+f y) := by unfold d; rw [add_comm x (f y)]; ring
  have B : d f y (f x)=y-f (f x+f y) := by rw [d,add_comm]
  unfold D
  rw [A,B,H']
  unfold z
  linarith [show f (f (f x+y)+f (x+f y))=f (f (x+f y)+f (f x+y)) by ring_nf]
lemma Sol.move {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    D f y (z f x y)≤D f y x := by
  rw [←sub_nonneg,S.key hx hy]
  have H := S.d_pos hy hx
  have H' := S.d_lt hy hx.le
  have Hz := S.z_pos hx hy
  have Hmono := S.anti (z f x y+y-d f y x) (z f x y+y) (by linarith) (by linarith)
  linarith [S.d_pos hy (S.pos x hx)]

lemma Sol.lattice {f} (S : Sol f) {x s : ℝ} (hx : 0<x) (hs : 0<s) (n : ℕ) :
    D f s (f (f x+(n:ℝ)*s))≤D f s x := by
  induction n with
  | zero => simp [S.inv x hx]
  | succ n ih =>
    have hp : 0<f x+(n:ℝ)*s := add_pos_of_pos_of_nonneg (S.pos x hx) (by positivity)
    have h := S.move (S.pos _ hp) hs
    unfold z at h
    rw [S.inv _ hp] at h
    simpa [Nat.cast_succ,add_mul,add_assoc] using h.trans ih

lemma Sol.one_step {f} (S : Sol f) (hn : f 1=1) {y : ℝ} (hy : 0<y) :
    f (1+y)+f (1+f y)=1 := by
  have H := S.eqn 1 y zero_lt_one hy
  rw [hn] at H
  have Hp : 0<f (1+y)+f (1+f y) := add_pos (S.pos _ (by linarith)) (S.pos _ (by linarith [S.pos y hy]))
  have H' := S.unique_fixed Hp zero_lt_one (show f (f (1+y)+f (1+f y))=f (1+y)+f (1+f y) by
    rw [add_comm (f (1+y)) (f (1+f y))] at ⊢
    linarith [H]) hn
  exact H'

lemma reciprocal_sol (c : ℝ) (hc : 0<c) : Sol (fun x => c/x) := by
  refine ⟨fun x hx => div_pos hc hx,?_,?_,?_,?_⟩
  · intro x y hx hxy
    exact div_le_div_of_nonneg_left hc.le hx hxy
  · intro x hx; field_simp
  · exact continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h)
  · intro x y hx hy
    dsimp
    have hp1 : 0<x+y := add_pos hx hy
    have hp2 : 0<c/x+c/y := add_pos (div_pos hc hx) (div_pos hc hy)
    have hp3 : 0<x+c/y := add_pos hx (div_pos hc hy)
    have hp4 : 0<c/x+y := add_pos (div_pos hc hx) hy
    have hp5 : 0<c/(x+c/y)+c/(c/x+y) := add_pos (div_pos hc hp3) (div_pos hc hp4)
    field_simp
    ring
end Alsina
