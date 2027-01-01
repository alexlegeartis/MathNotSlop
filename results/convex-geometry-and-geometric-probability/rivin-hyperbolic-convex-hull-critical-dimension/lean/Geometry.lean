import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RH
open Finset
open scoped BigOperators
abbrev V (m:ℕ) := Fin m → ℝ
abbrev X (m:ℕ) := V m × V m
abbrev H (m:ℕ) := X m × ℝ

def sq {m:ℕ} (x:V m) : ℝ := ∑ i, (x i)^2
def sqX {m:ℕ} (x:X m) : ℝ := sq x.1+sq x.2
def sd {m:ℕ} (x y:X m) : ℝ := sqX (x-y)
def dotV {m:ℕ} (x y:V m) : ℝ := ∑ i,x i*y i
def dot {m:ℕ} (x y:X m) : ℝ := dotV x.1 y.1+dotV x.2 y.2
def e {m:ℕ} (i:Fin m) : V m := fun j=>if j=i then 1 else 0
def tang {m:ℕ} (i:Fin m) : X m := (e i,0)
def normal {m:ℕ} (i:Fin m) : X m := (0,e i)
def base {m:ℕ} (x:V m) : X m := (x,0)

def finiteIdeal {m:ℕ} (F:Set (V m)) : Set (X m) := base '' F ∪ Set.range normal

/-- Upper half-space hull of the finite-coordinate ideal set together
    with infinity. The first condition is all vertical halfspaces and
    the second all exterior hemispheres. Metric interpretation is the
    standard upper half-space model, not an assumed estimate. -/
def hull {m:ℕ} (F:Set (V m)) : Set (H m) :=
  {p | 0<p.2 ∧
    (∀ w:X m,∀ b:ℝ,(∀ s∈finiteIdeal F,dot w s≤b)→dot w p.1≤b) ∧
    (∀ (c:X m) (r:ℝ), 0 ≤ r → (∀ s:X m, s ∈ finiteIdeal F → r^2 ≤ sd s c) → r^2 ≤ sd p.1 c+p.2^2)}

lemma sq_nonneg {m:ℕ} (x:V m) : 0≤sq x := Finset.sum_nonneg (fun _ _=>_root_.sq_nonneg _)
lemma sq_le {m:ℕ} (x:V m) (i:Fin m) : (x i)^2≤sq x :=
  Finset.single_le_sum (fun j _=>_root_.sq_nonneg (x j)) (Finset.mem_univ i)
lemma sqX_nonneg {m:ℕ} (x:X m) : 0≤sqX x := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma sd_nonneg {m:ℕ} (x y:X m) : 0≤sd x y := sqX_nonneg _
lemma sq_zero {m:ℕ} : sq (0:V m)=0 := by simp [sq]
lemma sq_e {m:ℕ} (i:Fin m) : sq (e i)=1 := by simp [sq,e]
lemma e_apply_same {m:ℕ} (i:Fin m) : e i i=1:=by simp [e]
lemma dotV_e_left {m:ℕ} (i:Fin m) (x:V m) : dotV (e i) x=x i := by
  classical
  unfold dotV e
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
lemma dotV_zero_left {m:ℕ} (x:V m) : dotV 0 x=0:=by simp [dotV]
lemma dot_tang {m:ℕ} (i:Fin m) (x:X m) : dot (tang i) x=x.1 i := by
  simp [dot,tang,dotV_e_left,dotV_zero_left]
lemma dot_normal {m:ℕ} (i:Fin m) (x:X m) : dot (normal i) x=x.2 i := by
  simp [dot,normal,dotV_e_left,dotV_zero_left]
lemma dotV_neg_left {m:ℕ} (x y:V m) : dotV (-x) y= -dotV x y := by
  simp [dotV,Finset.sum_neg_distrib]
lemma dot_neg_left {m:ℕ} (x y:X m) : dot (-x) y= -dot x y := by
  unfold dot
  change dotV (-x.1) y.1+dotV (-x.2) y.2=_
  rw [dotV_neg_left,dotV_neg_left]
  ring

lemma sq_shift {m:ℕ} (x:V m) (w:ℝ) (i:Fin m) :
    sq (fun j=>x j-w*e i j)=sq x-2*w*x i+w^2 := by
  classical
  have E:∀j:Fin m,(x j-w*e i j)^2=(x j)^2+(if j=i then -2*w*x i+w^2 else 0) := by
    intro j
    by_cases h:j=i
    · subst j; simp [e]; ring
    · simp [e,h]
  unfold sq
  simp_rw [E,Finset.sum_add_distrib]
  simp
  ring

lemma coord_sq_left {m:ℕ} (a b:X m) (i:Fin m) : (a.1 i-b.1 i)^2≤sd a b := by
  exact (sq_le (a.1-b.1) i).trans (le_add_of_nonneg_right (sq_nonneg (a.2-b.2)))
lemma coord_sq_right {m:ℕ} (a b:X m) (i:Fin m) : (a.2 i-b.2 i)^2≤sd a b := by
  exact (sq_le (a.2-b.2) i).trans (le_add_of_nonneg_left (sq_nonneg (a.1-b.1)))

lemma coord_bound {u t:ℝ} (ht:0≤t) (h:u^2≤t^2) : |u|≤t := by
  rw [abs_le]
  constructor <;> nlinarith
lemma finiteIdeal_base {m:ℕ} {F:Set (V m)} {f:V m} (hf:f∈F) : base f∈finiteIdeal F :=
  Or.inl ⟨f,hf,rfl⟩
lemma finiteIdeal_normal {m:ℕ} (F:Set (V m)) (i:Fin m) : normal i∈finiteIdeal F := Or.inr ⟨i,rfl⟩

/-- A radius 2t hemisphere centered at the horizontal coordinate must
    contain an ideal point. This avoids any compact nearest-point theorem. -/
theorem near_ideal {m:ℕ} {F:Set (V m)} {p:H m} (hp:p∈hull F) :
    ∃ s∈finiteIdeal F, sd s p.1 < (2*p.2)^2 := by
  by_contra! h
  have H:=hp.2.2 p.1 (2*p.2) (by linarith [hp.1]) h
  have He:sd p.1 p.1=0:=by simp [sd,sqX,sq_zero,sub_self]
  rw [He] at H
  nlinarith [hp.1]

lemma sd_symm {m:ℕ} (a b:X m) : sd a b=sd b a := by
  unfold sd sqX sq
  change (∑ i:Fin m,(a.1 i-b.1 i)^2)+(∑ i:Fin m,(a.2 i-b.2 i)^2)=(∑ i:Fin m,(b.1 i-a.1 i)^2)+(∑ i:Fin m,(b.2 i-a.2 i)^2)
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

/-- Tangent hemispheres of radius 1/4 centered at (x, ±e_i/4)
    avoid every ideal point: the plane is tangent, and normal points
    are at least 3/4 away in some coordinate. -/
lemma plane_tangent_empty {m:ℕ} {F:Set (V m)} (x:V m) (i:Fin m)
    (w:ℝ) (hw:|w|=1/4) :
    ∀ s∈finiteIdeal F,(1/4:ℝ)^2≤sd s (x,fun j=>w*e i j) := by
  classical
  intro s hs
  rcases hs with ⟨f,hf,rfl⟩|⟨j,rfl⟩
  · have H:=coord_sq_right (base f) (x,fun j=>w*e i j) i
    change (0-w*e i i)^2≤_ at H
    rw [e_apply_same] at H
    have hw2:w^2=(1/4:ℝ)^2:=by rw [←sq_abs w,hw]
    nlinarith
  · have H:=coord_sq_right (normal j) (x,fun k=>w*e i k) j
    have Hwp:=abs_le.mp (le_of_eq hw)
    by_cases h:j=i
    · subst j
      change (e i i-w*e i i)^2≤_ at H
      rw [e_apply_same] at H
      nlinarith [_root_.sq_nonneg w]
    · change (e j j-w*e i j)^2≤_ at H
      rw [e_apply_same] at H
      have hz:e i j=0:=by simp [e,h]
      rw [hz] at H
      nlinarith

/-- If the nearby ideal point lies in the equatorial plane, the normal
    coordinates are bounded quadratically in height, not linearly. -/
theorem plane_near {m:ℕ} {F:Set (V m)} {p:H m} (hp:p∈hull F)
    {f:V m} (h:sd (base f) p.1 < (2*p.2)^2) :
    (∀ i,|p.1.1 i-f i|≤2*p.2) ∧ (∀ i,|p.1.2 i|≤10*p.2^2) := by
  have ht:=hp.1
  have ht0:0≤2*p.2:=by linarith
  have hsymm:sd p.1 (base f)<(2*p.2)^2:=by rwa [sd_symm]
  constructor
  · intro i
    apply coord_bound ht0
    exact (coord_sq_left p.1 (base f) i).trans hsymm.le
  · intro i
    have hn:sq p.1.2 < (2*p.2)^2 := by
      change sq (p.1.1-f)+sq (p.1.2-0)<(2*p.2)^2 at hsymm
      rw [sub_zero] at hsymm
      linarith [sq_nonneg (p.1.1-f)]
    have H: ∀ w:ℝ, |w|=1/4 → (1/4:ℝ)^2≤sq p.1.2-2*w*p.1.2 i+w^2+p.2^2 := by
      intro w hw
      have hh:=hp.2.2 (p.1.1,fun j=>w*e i j) (1/4) (by norm_num)
        (plane_tangent_empty (F:=F) p.1.1 i w hw)
      change (1/4:ℝ)^2≤sq (p.1.1-p.1.1)+sq (fun j=>p.1.2 j-w*e i j)+p.2^2 at hh
      simpa [sub_self,sq_zero,sq_shift] using hh
    have hplus:=H (1/4) (by norm_num)
    have hminus:=H (-1/4) (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith

/-- Other ideal points have a coordinate separated by one from an
    isolated normal point. This permits small tangent hemispheres in
    *all* coordinate directions there. -/
lemma isolated_tangent_empty {m:ℕ} {F:Set (V m)} (i:Fin m) (u:X m)
    (hu:∀ j,|u.1 j|≤1/4 ∧ |u.2 j|≤1/4)
    (hun:sqX u=(1/4:ℝ)^2) :
    ∀ s∈finiteIdeal F,(1/4:ℝ)^2≤sd s (normal i+u) := by
  classical
  intro s hs
  rcases hs with ⟨f,hf,rfl⟩|⟨j,rfl⟩
  · have H:=coord_sq_right (base f) (normal i+u) i
    change (0-(e i i+u.2 i))^2≤_ at H
    rw [e_apply_same] at H
    have hu':=abs_le.mp (hu i).2
    nlinarith
  · by_cases h:j=i
    · subst j
      have HH:normal i-(normal i+u)= -u:=by abel
      rw [sd,HH]
      change sq (-u.1)+sq (-u.2)≥_
      have hs:∀ x:V m,sq (-x)=sq x:=by intro x; simp [sq]
      rw [hs,hs]
      exact hun.ge
    · have H:=coord_sq_right (normal j) (normal i+u) i
      change (e j i-(e i i+u.2 i))^2≤_ at H
      have hz:e j i=0:=by simp [e,Ne.symm h]
      rw [hz,e_apply_same] at H
      have hu':=abs_le.mp (hu i).2
      nlinarith

lemma tangent_x_data {m:ℕ} (i:Fin m) (w:ℝ) (hw:|w|=1/4) :
    (∀ j,|(fun k=>w*e i k) j|≤1/4) ∧ sq (fun k=>w*e i k)=(1/4:ℝ)^2 := by
  classical
  constructor
  · intro j
    by_cases h:j=i <;> simp [e,h,hw]
  · have E:∀ j:Fin m,(w*e i j)^2=(if j=i then w^2 else 0):=by intro j; by_cases h:j=i <;> simp [e,h]
    unfold sq
    simp_rw [E]
    simp
    rw [←sq_abs w,hw]
    norm_num

/-- At each isolated normal point all horizontal coordinates lie in
    a quadratic-width box near the boundary. -/
theorem isolated_near {m:ℕ} {F:Set (V m)} {p:H m} (hp:p∈hull F)
    (i:Fin m) (h:sd (normal i) p.1 < (2*p.2)^2) :
    ∀ j,|p.1.1 j|≤10*p.2^2 ∧ |p.1.2 j-e i j|≤10*p.2^2 := by
  have hsymm:sd p.1 (normal i)<(2*p.2)^2:=by rwa [sd_symm]
  intro j
  have HL:∀ w:ℝ,|w|=1/4→(1/4:ℝ)^2≤sd p.1 (normal i)-2*w*p.1.1 j+w^2+p.2^2:=by
    intro w hw
    obtain ⟨hc,hs⟩:=tangent_x_data j w hw
    let u:X m:=(fun k=>w*e j k,0)
    have H:=hp.2.2 (normal i+u) (1/4) (by norm_num)
      (isolated_tangent_empty i u (by intro k; exact ⟨hc k,by norm_num [u]⟩)
       (by simp [sqX,u,hs,sq_zero]))
    have E:sd p.1 (normal i+u)=sd p.1 (normal i)-2*w*p.1.1 j+w^2:=by
      unfold sd sqX
      simp only [normal,u,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,add_zero,zero_add,sub_zero]
      change sq (fun k=>p.1.1 k-w*e j k)+sq (p.1.2-e i)=sq p.1.1+sq (p.1.2-e i)-2*w*p.1.1 j+w^2
      rw [sq_shift]
      ring
    rwa [E] at H
  have HR:∀ w:ℝ,|w|=1/4→(1/4:ℝ)^2≤sd p.1 (normal i)-2*w*(p.1.2 j-e i j)+w^2+p.2^2:=by
    intro w hw
    obtain ⟨hc,hs⟩:=tangent_x_data j w hw
    let u:X m:=(0,fun k=>w*e j k)
    have H:=hp.2.2 (normal i+u) (1/4) (by norm_num)
      (isolated_tangent_empty i u (by intro k; exact ⟨by norm_num [u],hc k⟩)
       (by simp [sqX,u,hs,sq_zero]))
    have E:sd p.1 (normal i+u)=sd p.1 (normal i)-2*w*(p.1.2 j-e i j)+w^2:=by
      unfold sd sqX
      simp only [normal,u,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,add_zero,zero_add,sub_zero]
      have eq:(p.1.2-(e i+(fun k=>w*e j k)))=(fun k=>(p.1.2-e i) k-w*e j k):=by funext k; simp; ring
      change sq p.1.1+sq (p.1.2-(e i+(fun k=>w*e j k)))=sq p.1.1+sq (p.1.2-e i)-2*w*(p.1.2 j-e i j)+w^2
      rw [eq,sq_shift]
      change sq p.1.1+(sq (p.1.2-e i)-2*w*(p.1.2 j-e i j)+w^2)=_
      ring
    rwa [E] at H
  have h1:=HL (1/4) (by norm_num)
  have h2:=HL (-1/4) (by norm_num)
  have h3:=HR (1/4) (by norm_num)
  have h4:=HR (-1/4) (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

end RH
