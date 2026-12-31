import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace SquareTwist

abbrev ZP := ℤ × ℤ
abbrev P := ℝ × ℝ
abbrev Quad := Fin 4 → ZP

def rp (a : ZP) : P := ((a.1:ℝ),(a.2:ℝ))
def cz (a b p : ZP) : ℤ := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
def cross (a b p : P) : ℝ := (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)

def mix (a b : P) (t : ℝ) : P := ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)
def seg (a b p : P) : Prop := ∃ t : ℝ, 0≤t ∧ t≤1 ∧ p=mix a b t
def openSeg (a b p : P) : Prop := ∃ t : ℝ, 0<t ∧ t<1 ∧ p=mix a b t

def StrictQuad (q : Quad) : Prop := ∀ i : Fin 4,
  0<cz (q i) (q (i+1)) (q (i+2)) ∧ 0<cz (q i) (q (i+1)) (q (i+3))
def closedQ (q : Quad) (p : P) : Prop := ∀ i : Fin 4, 0≤cross (rp (q i)) (rp (q (i+1))) p
def openQ (q : Quad) (p : P) : Prop := ∀ i : Fin 4, 0<cross (rp (q i)) (rp (q (i+1))) p

lemma cz_cast (a b p : ZP) : (cz a b p:ℝ)=cross (rp a) (rp b) (rp p) := by
  simp [cz,cross,rp]

@[simp] lemma cross_left (a b : P) : cross a b a=0 := by simp [cross]
@[simp] lemma cross_right (a b : P) : cross a b b=0 := by simp [cross]; ring
lemma cross_cycle (a b c : P) : cross a b c = cross b c a := by unfold cross; ring
lemma cross_neg_swap (a b c : P) : cross a b c = -cross b a c := by unfold cross; ring
lemma cross_mix (a b p q : P) (t : ℝ) :
    cross a b (mix p q t) = (1-t)*cross a b p + t*cross a b q := by unfold cross mix; simp; ring

lemma strict_quad_real {q : Quad} (h : StrictQuad q) (i : Fin 4) :
    0<cross (rp (q i)) (rp (q (i+1))) (rp (q (i+2))) ∧
    0<cross (rp (q i)) (rp (q (i+1))) (rp (q (i+3))) := by
  have hh := h i
  rw [← cz_cast,← cz_cast]
  exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩

lemma quad_vertex_nonneg {q : Quad} (h : StrictQuad q) (i j : Fin 4) :
    0≤cross (rp (q i)) (rp (q (i+1))) (rp (q j)) := by
  have hj : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by fin_cases i <;> fin_cases j <;> decide
  rcases hj with rfl|rfl|rfl|rfl
  · simp
  · simp
  · exact (strict_quad_real h i).1.le
  · exact (strict_quad_real h i).2.le

lemma vertex_closed {q : Quad} (h : StrictQuad q) (j : Fin 4) : closedQ q (rp (q j)) := fun i=>quad_vertex_nonneg h i j
lemma open_closed {q : Quad} {p : P} (h : openQ q p) : closedQ q p := fun i=>(h i).le

lemma closed_mix {q : Quad} {p r : P} {t : ℝ} (hp : closedQ q p) (hr : closedQ q r)
    (ht : 0≤t) (ht1 : t≤1) : closedQ q (mix p r t) := by
  intro i; rw [cross_mix]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp i)) (mul_nonneg ht (hr i))

lemma open_mix {q : Quad} {p r : P} {t : ℝ} (hp : openQ q p) (hr : openQ q r)
    (ht : 0≤t) (ht1 : t≤1) : openQ q (mix p r t) := by
  intro i; rw [cross_mix]
  by_cases h : t=0
  · simpa [h] using hp i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (hp i).le) (mul_pos (lt_of_le_of_ne ht (Ne.symm h)) (hr i))

lemma closed_open_mix {q : Quad} {p r : P} {t : ℝ} (hp : closedQ q p) (hr : openQ q r)
    (ht : 0<t) (ht1 : t≤1) : openQ q (mix p r t) := by
  intro i; rw [cross_mix]; exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (hp i)) (mul_pos ht (hr i))

lemma center_open {q : Quad} (h : StrictQuad q) : openQ q (mix (rp (q 0)) (rp (q 2)) (1/2)) := by
  intro i; rw [cross_mix]
  have h0 := quad_vertex_nonneg h i 0
  have h2 := quad_vertex_nonneg h i 2
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl|rfl
  · have hpos : 0<cross (rp (q 0)) (rp (q (0+1))) (rp (q 2)) := (strict_quad_real h 0).1
    linarith
  · have hpos : 0<cross (rp (q 1)) (rp (q (1+1))) (rp (q 0)) := (strict_quad_real h 1).2
    linarith
  · have hpos : 0<cross (rp (q 2)) (rp (q (2+1))) (rp (q 0)) := (strict_quad_real h 2).1
    linarith
  · have hpos : 0<cross (rp (q 3)) (rp (q (3+1))) (rp (q 2)) := (strict_quad_real h 3).2
    linarith

lemma cross_eq_zero_collinear {a b p : P} (hne : a≠b) (h : cross a b p=0) : ∃ t : ℝ, p=mix a b t := by
  by_cases hx : a.1=b.1
  · have hy : a.2≠b.2 := fun hh=>hne (Prod.ext hx hh)
    have hy' : b.2-a.2≠0 := sub_ne_zero.mpr hy.symm
    have hpx : p.1=a.1 := by
      unfold cross at h; rw [← hx,sub_self,zero_mul,zero_sub,neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy')
    refine ⟨(p.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · simp [mix,hpx,←hx]; ring
    · simp only [mix]; field_simp [hy']; ring
  · have hx' : b.1-a.1≠0 := sub_ne_zero.mpr (fun hh=>hx hh.symm)
    refine ⟨(p.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
    · simp only [mix]; field_simp [hx']; ring
    · simp only [mix]; field_simp [hx']; unfold cross at h; linarith

lemma seg_swap {a b p : P} : seg a b p ↔ seg b a p := by
  constructor <;> rintro ⟨t,ht,ht1,rfl⟩ <;> refine ⟨1-t,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring

lemma openSeg_swap {a b p : P} : openSeg a b p ↔ openSeg b a p := by
  constructor <;> rintro ⟨t,ht,ht1,rfl⟩ <;> refine ⟨1-t,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [mix] <;> ring

lemma edge_neq {q : Quad} (h : StrictQuad q) (i : Fin 4) : rp (q i)≠rp (q (i+1)) := by
  intro he; have hp := (strict_quad_real h i).1; rw [←he] at hp; simp [cross] at hp

lemma edge_in_closed {q : Quad} (h : StrictQuad q) {i : Fin 4} {p : P}
    (hp : seg (rp (q i)) (rp (q (i+1))) p) : closedQ q p := by
  obtain ⟨t,ht,ht1,rfl⟩ := hp
  exact closed_mix (vertex_closed h i) (vertex_closed h (i+1)) ht ht1

lemma edge_cross_zero {q : Quad} {i : Fin 4} {p : P} (hp : seg (rp (q i)) (rp (q (i+1))) p) :
    cross (rp (q i)) (rp (q (i+1))) p=0 := by
  obtain ⟨t,_,_,rfl⟩ := hp; simp [cross_mix]

lemma on_edge_of_closed_cross_zero {q : Quad} (h : StrictQuad q) {p : P} (hp : closedQ q p)
    (i : Fin 4) (hz : cross (rp (q i)) (rp (q (i+1))) p=0) : seg (rp (q i)) (rp (q (i+1))) p := by
  obtain ⟨t,rfl⟩ := cross_eq_zero_collinear (edge_neq h i) hz
  have hp0 := hp (i+3)
  have hp1 := hp (i+1)
  have hs0 := (strict_quad_real h (i+3)).1
  have hs1 := (strict_quad_real h (i+1)).2
  have h0 : i+3+1=i := by fin_cases i <;> decide
  have h1 : i+3+2=i+1 := by fin_cases i <;> decide
  have h2 : i+1+1=i+2 := by fin_cases i <;> decide
  have h3 : i+1+3=i := by fin_cases i <;> decide
  rw [h0,h1] at hs0
  rw [h2,h3] at hs1
  rw [h0,cross_mix,cross_right, mul_zero,zero_add] at hp0
  rw [h2,cross_mix,cross_left,mul_zero,add_zero] at hp1
  exact ⟨t,nonneg_of_mul_nonneg_left hp0 hs0,sub_nonneg.mp (nonneg_of_mul_nonneg_left hp1 hs1),rfl⟩

/-- The boundary of the closed halfplane polygon is exactly the four side segments. -/
theorem quad_boundary {q : Quad} (h : StrictQuad q) (p : P) : closedQ q p ∧ ¬openQ q p ↔
    ∃ i : Fin 4, seg (rp (q i)) (rp (q (i+1))) p := by
  constructor
  · rintro ⟨hp,hn⟩
    unfold openQ at hn
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,on_edge_of_closed_cross_zero h hp i (le_antisymm hi (hp i))⟩
  · rintro ⟨i,hi⟩; exact ⟨edge_in_closed h hi,fun ho=> (ne_of_gt (ho i)) (edge_cross_zero hi)⟩

end SquareTwist
