import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
open MeasureTheory Set
open scoped ENNReal
namespace RV
noncomputable section

abbrev Plane := ℝ × ℝ
def I : Set ℝ := Icc (-1/4) (1/4)
def B : Set Plane := {x | x.1^2+x.2^2 < (1/4:ℝ)^2}
def sq (x:Plane) : ℝ := x.1^2+x.2^2
def dot (x y:Plane) : ℝ := x.1*y.1+x.2*y.2
lemma I_meas : MeasurableSet I := measurableSet_Icc
lemma B_meas : MeasurableSet B := by
  exact measurableSet_lt (by fun_prop : Measurable (fun x:Plane => x.1^2+x.2^2)) measurable_const
lemma B_subset : B ⊆ I ×ˢ I := by
  rintro ⟨x,y⟩ h
  change x^2+y^2 < (1/4:ℝ)^2 at h
  change (-1/4≤x ∧ x≤1/4) ∧ (-1/4≤y ∧ y≤1/4)
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  constructor <;> constructor <;> nlinarith
lemma inner_subset : Ioo (-1/8:ℝ) (1/8) ×ˢ Ioo (-1/8:ℝ) (1/8) ⊆ B := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x^2+y^2 < (1/4:ℝ)^2
  have hx' : x^2 < (1/8:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  have hy' : y^2 < (1/8:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy.1)]
  nlinarith

/-- All four orthonormality conditions for rows and columns; redundant
conditions facilitate exact algebra without changing the set O(2). -/
def ortho (q : Plane × Plane) : Prop :=
  sq q.1 = 1 ∧ sq q.2 = 1 ∧ dot q.1 q.2 = 0 ∧
  q.1.1^2+q.2.1^2=1 ∧ q.1.2^2+q.2.2^2=1 ∧
  q.1.1*q.1.2+q.2.1*q.2.2=0

def O := {q : Plane × Plane // ortho q}
instance : MeasurableSpace O := inferInstanceAs (MeasurableSpace {q : Plane × Plane // ortho q})
def act (q:O) (x:Plane) : Plane := (dot q.val.1 x,dot q.val.2 x)
def trans (q:O) : O :=
  ⟨((q.val.1.1,q.val.2.1),(q.val.1.2,q.val.2.2)),by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := q.property
    exact ⟨h4,h5,h6,h1,h2,h3⟩⟩
lemma act_meas (q:O) : Measurable (act q) := by unfold act dot; fun_prop
lemma act_joint : Measurable (fun x : O × Plane => act x.1 x.2) := by
  unfold act dot
  fun_prop
lemma act_add (q:O) (x y:Plane) : act q (x+y)=act q x+act q y := by
  rcases q with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hq⟩
  rcases x with ⟨x,w⟩; rcases y with ⟨u,v⟩
  ext <;> simp [act,dot] <;> ring
def scale (r:ℝ) (x:Plane) : Plane := (r*x.1,r*x.2)
lemma scale_meas (r:ℝ) : Measurable (scale r) := by unfold scale; fun_prop
lemma act_scale (q:O) (r:ℝ) (x:Plane) : act q (scale r x)=scale r (act q x) := by
  ext <;> simp [act,dot,scale] <;> ring
lemma act_sq (q:O) (x:Plane) : sq (act q x)=sq x := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := q.property
  unfold sq act dot
  rcases q with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hq⟩
  rcases x with ⟨x,y⟩
  change a^2+c^2=1 at ha
  change b^2+d^2=1 at hb
  change a*b+c*d=0 at hc
  change (a*x+b*y)^2+(c*x+d*y)^2=x^2+y^2
  linear_combination x^2*ha+y^2*hb+2*x*y*hc
lemma act_preimage_B (q:O) : act q ⁻¹' B=B := by
  ext x
  change sq (act q x)<(1/4:ℝ)^2 ↔ sq x<(1/4:ℝ)^2
  rw [act_sq]
lemma trans_act (q:O) (x:Plane) : act (trans q) (act q x)=x := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := q.property
  rcases q with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hq⟩
  rcases x with ⟨x,y⟩
  change a^2+c^2=1 at ha
  change b^2+d^2=1 at hb
  change a*b+c*d=0 at hc
  apply Prod.ext
  · change a*(a*x+b*y)+c*(c*x+d*y)=x
    linear_combination x*ha+y*hc
  · change b*(a*x+b*y)+d*(c*x+d*y)=y
    linear_combination x*hc+y*hb
lemma trans_trans (q:O) : trans (trans q)=q := by
  apply Subtype.ext
  rfl
lemma act_trans (q:O) (x:Plane) : act q (act (trans q) x)=x := by
  have h:=trans_act (trans q) x
  rwa [trans_trans] at h

end
end RV
