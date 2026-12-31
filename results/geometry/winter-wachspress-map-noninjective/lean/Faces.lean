import Axis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
open Set
namespace WinterW

abbrev V3 := ℝ × ℝ × ℝ
abbrev Lab := Fin 6
def dot3 (x y:V3):ℝ:=x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def p (i:Lab):V3:=
  match i.val with
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | 3 => (-1,-1,1)
  | 4 => (0,hi,0)
  | _ => (0,-hi,0)

def q (i:Lab):V3:=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (-1,0,0)
  | 3 => (0,-1,1/4)
  | 4 => (0,0,1)
  | _ => (0,0,-1)

@[simp] lemma p0:p (0:Lab)=(1,1,1):=rfl

@[simp] lemma p1:p (1:Lab)=(1,-1,-1):=rfl

@[simp] lemma p2:p (2:Lab)=(-1,1,-1):=rfl

@[simp] lemma p3:p (3:Lab)=(-1,-1,1):=rfl

@[simp] lemma p4:p (4:Lab)=(0,hi,0):=rfl

@[simp] lemma p5:p (5:Lab)=(0,-hi,0):=rfl

@[simp] lemma q0:q (0:Lab)=(1,0,0):=rfl

@[simp] lemma q1:q (1:Lab)=(0,1,0):=rfl

@[simp] lemma q2:q (2:Lab)=(-1,0,0):=rfl

@[simp] lemma q3:q (3:Lab)=(0,-1,1/4):=rfl

@[simp] lemma q4:q (4:Lab)=(0,0,1):=rfl

@[simp] lemma q5:q (5:Lab)=(0,0,-1):=rfl

def P : Set V3 := convexHull ℝ (range p)
def Q : Set V3 := convexHull ℝ (range q)

/-- Nonempty proper exposed faces via their exact vertex labels.
For finite convex hulls this is the usual supporting-hyperplane
face description; empty and full faces are common automatically. -/
def ExposedLabels (v:Lab→V3)(F:Set Lab):Prop:=
  F.Nonempty ∧ ∃ u:V3,∃ c:ℝ,
    u≠0 ∧ (∀ i,dot3 (v i) u≤c) ∧ (∀ i,i∈F↔dot3 (v i) u=c)

def Allowed (F:Set Lab):Prop:=
  F.Nonempty ∧ ¬(0∈F∧2∈F) ∧ ¬(1∈F∧3∈F) ∧ ¬(4∈F∧5∈F)

lemma p_necessary {F:Set Lab}(h:ExposedLabels p F):Allowed F:=by
  obtain ⟨hne,⟨x,y,z⟩,c,hu,hb,he⟩:=h
  have h0:=hb 0; have h1:=hb 1; have h2:=hb 2
  have h3:=hb 3; have h4:=hb 4; have h5:=hb 5
  norm_num [dot3,hi,eta] at h0 h1 h2 h3 h4 h5
  have finish (hx:x=0)(hy:y=0)(hz:z=0):False:=hu (by simp [hx,hy,hz])
  refine ⟨hne,?_,?_,?_⟩
  · rintro ⟨ha,hc⟩
    have H0:=(he 0).mp ha
    have H2:=(he 2).mp hc
    norm_num [dot3,hi,eta] at H0 H2
    exact finish (by linarith) (by linarith) (by linarith)
  · rintro ⟨hb,hd⟩
    have H1:=(he 1).mp hb
    have H3:=(he 3).mp hd
    norm_num [dot3,hi,eta] at H1 H3
    exact finish (by linarith) (by linarith) (by linarith)
  · rintro ⟨he',hf⟩
    have H4:=(he 4).mp he'
    have H5:=(he 5).mp hf
    norm_num [dot3,hi,eta] at H4 H5
    exact finish (by linarith) (by linarith) (by linarith)

lemma q_necessary {F:Set Lab}(h:ExposedLabels q F):Allowed F:=by
  obtain ⟨hne,⟨x,y,z⟩,c,hu,hb,he⟩:=h
  have h0:=hb 0; have h1:=hb 1; have h2:=hb 2
  have h3:=hb 3; have h4:=hb 4; have h5:=hb 5
  norm_num [dot3] at h0 h1 h2 h3 h4 h5
  have finish (hx:x=0)(hy:y=0)(hz:z=0):False:=hu (by simp [hx,hy,hz])
  refine ⟨hne,?_,?_,?_⟩
  · rintro ⟨ha,hc⟩
    have H0:=(he 0).mp ha
    have H2:=(he 2).mp hc
    norm_num [dot3] at H0 H2
    exact finish (by linarith) (by linarith) (by linarith)
  · rintro ⟨hb,hd⟩
    have H1:=(he 1).mp hb
    have H3:=(he 3).mp hd
    norm_num [dot3] at H1 H3
    exact finish (by linarith) (by linarith) (by linarith)
  · rintro ⟨he',hf⟩
    have H4:=(he 4).mp he'
    have H5:=(he 5).mp hf
    norm_num [dot3] at H4 H5
    exact finish (by linarith) (by linarith) (by linarith)

def sel (F:Set Lab)(i j:Lab):ℝ:=by
  classical
  exact if i∈F then 1 else if j∈F then -1 else 0

lemma sel_bounds (F:Set Lab)(i j:Lab):-1≤sel F i j ∧ sel F i j≤1:=by
  unfold sel
  split_ifs <;> norm_num

lemma sel_pos_iff (F:Set Lab)(i j:Lab):sel F i j=1↔i∈F:=by
  unfold sel
  split_ifs <;> simp_all <;> norm_num
lemma sel_neg_iff (F:Set Lab)(i j:Lab)(h:¬(i∈F∧j∈F)):sel F i j= -1↔j∈F:=by
  unfold sel
  split_ifs <;> simp_all <;> norm_num

lemma linear_le_eq (t a b:ℝ)(ht:t≤1)(ha:0<a):
    t*a+b≤a+b ∧ (t*a+b=a+b↔t=1):=by
  have H:=mul_le_mul_of_nonneg_right ht ha.le
  constructor
  · linarith
  · constructor
    · intro he
      by_contra hn
      have hh:t<1:=lt_of_le_of_ne ht hn
      have hmul:=mul_lt_mul_of_pos_right hh ha
      linarith
    · rintro rfl;ring

theorem p_sufficient {F:Set Lab}(h:Allowed F):ExposedLabels p F:=by
  classical
  let A:=sel F 0 2
  let B:=sel F 1 3
  let C:=sel F 4 5
  let Y:=C/hi
  let U:=A*(1-Y)
  let V:=B*(1+Y)
  let u:V3:=((U+V)/2,Y,(U-V)/2)
  have ha: -1≤A ∧ A≤1:=sel_bounds F 0 2
  have hb: -1≤B ∧ B≤1:=sel_bounds F 1 3
  have hc: -1≤C ∧ C≤1:=sel_bounds F 4 5
  have hh:0<hi:=by linarith [hi_gt]
  have hy:-1<Y ∧ Y<1:=by
    dsimp [Y]
    exact ⟨(lt_div_iff₀ hh).mpr (by linarith [hi_gt,hc.1]),(div_lt_iff₀ hh).mpr (by linarith [hi_gt,hc.2])⟩
  have e0:dot3 (p 0) u=A*(1-Y)+Y:=by simp [dot3,u,U,V];ring
  have e2:dot3 (p 2) u=(-A)*(1-Y)+Y:=by simp [dot3,u,U,V];ring
  have e1:dot3 (p 1) u=B*(1+Y)-Y:=by simp [dot3,u,U,V];ring
  have e3:dot3 (p 3) u=(-B)*(1+Y)-Y:=by simp [dot3,u,U,V];ring
  have e4:dot3 (p 4) u=C:=by
    simp [dot3,u,Y];field_simp [hh.ne']
  have e5:dot3 (p 5) u= -C:=by
    simp [dot3,u,Y];field_simp [hh.ne']
  have H0:=linear_le_eq A (1-Y) Y ha.2 (by linarith [hy.2])
  have H2:=linear_le_eq (-A) (1-Y) Y (by linarith [ha.1]) (by linarith [hy.2])
  have H1:=linear_le_eq B (1+Y) (-Y) hb.2 (by linarith [hy.1])
  have H3:=linear_le_eq (-B) (1+Y) (-Y) (by linarith [hb.1]) (by linarith [hy.1])
  rw [show (1-Y)+Y=1 by ring] at H0 H2
  rw [show (1+Y)+(-Y)=1 by ring] at H1 H3
  have bound:∀ i,dot3 (p i) u≤1:=by
    intro i
    fin_cases i
    · change dot3 (p (0:Lab)) u≤1
      rw [e0];linarith [H0.1]
    · change dot3 (p (1:Lab)) u≤1
      rw [e1];linarith [H1.1]
    · change dot3 (p (2:Lab)) u≤1
      rw [e2];linarith [H2.1]
    · change dot3 (p (3:Lab)) u≤1
      rw [e3];linarith [H3.1]
    · change dot3 (p (4:Lab)) u≤1
      rw [e4];exact hc.2
    · change dot3 (p (5:Lab)) u≤1
      rw [e5];linarith [hc.1]
  have labels:∀ i,i∈F↔dot3 (p i) u=1:=by
    intro i
    fin_cases i
    · change (0:Lab)∈F↔dot3 (p 0) u=1
      rw [e0,H0.2]
      exact (sel_pos_iff F 0 2).symm
    · change (1:Lab)∈F↔dot3 (p 1) u=1
      rw [e1,sub_eq_add_neg,H1.2]
      exact (sel_pos_iff F 1 3).symm
    · change (2:Lab)∈F↔dot3 (p 2) u=1
      rw [e2,H2.2]
      change _↔ -sel F 0 2=1
      rw [neg_eq_iff_eq_neg]
      exact (sel_neg_iff F 0 2 h.2.1).symm
    · change (3:Lab)∈F↔dot3 (p 3) u=1
      rw [e3,sub_eq_add_neg,H3.2]
      change _↔ -sel F 1 3=1
      rw [neg_eq_iff_eq_neg]
      exact (sel_neg_iff F 1 3 h.2.2.1).symm
    · change (4:Lab)∈F↔dot3 (p 4) u=1
      rw [e4];exact (sel_pos_iff F 4 5).symm
    · change (5:Lab)∈F↔dot3 (p 5) u=1
      rw [e5];change _↔ -sel F 4 5=1
      rw [neg_eq_iff_eq_neg]
      exact (sel_neg_iff F 4 5 h.2.2.2).symm
  have hn:u≠0:=by
    intro he
    obtain ⟨i,hi⟩:=h.1
    have H:=(labels i).mp hi
    rw [he] at H
    simp [dot3] at H
  exact ⟨h.1,u,1,hn,bound,labels⟩

theorem q_sufficient {F:Set Lab}(h:Allowed F):ExposedLabels q F:=by
  classical
  let X:=sel F 0 2
  let Z:=sel F 4 5
  let Y:ℝ:=if 1∈F then 1 else if 3∈F then Z/4-1 else Z/8
  let u:V3:=(X,Y,Z)
  have hx: -1≤X ∧ X≤1:=sel_bounds F 0 2
  have hz: -1≤Z ∧ Z≤1:=sel_bounds F 4 5
  have hy1:Y≤1 ∧ (Y=1↔1∈F):=by
    unfold Y
    split_ifs with h1 h3
    · simp [h1]
    · have hlt:Z/4-1<1:=by linarith [hz.2]
      exact ⟨hlt.le,by simp [h1,hlt.ne]⟩
    · have hlt:Z/8<1:=by linarith [hz.2]
      exact ⟨hlt.le,by simp [h1,hlt.ne]⟩
  have hy3:-Y+Z/4≤1 ∧ (-Y+Z/4=1↔3∈F):=by
    unfold Y
    split_ifs with h1 h3
    · have hn:3∉F:=fun hh=>h.2.2.1 ⟨h1,hh⟩
      have hlt: -(1:ℝ)+Z/4<1:=by linarith [hz.2]
      exact ⟨hlt.le,by simp [hn,hlt.ne]⟩
    · constructor
      · linarith
      · simp [h3]
    · have hlt: -(Z/8)+Z/4<1:=by linarith [hz.2]
      exact ⟨hlt.le,by simp [h3,hlt.ne]⟩
  have bound:∀ i,dot3 (q i) u≤1:=by
    intro i
    fin_cases i
    · change dot3 (q (0:Lab)) u≤1
      simpa [dot3,u] using hx.2
    · change dot3 (q (1:Lab)) u≤1
      simpa [dot3,u] using hy1.1
    · change dot3 (q (2:Lab)) u≤1
      simp [dot3,u];linarith [hx.1]
    · change dot3 (q (3:Lab)) u≤1
      simp [dot3,u];linarith [hy3.1]
    · change dot3 (q (4:Lab)) u≤1
      simpa [dot3,u] using hz.2
    · change dot3 (q (5:Lab)) u≤1
      simp [dot3,u];linarith [hz.1]
  have labels:∀ i,i∈F↔dot3 (q i) u=1:=by
    intro i
    fin_cases i
    · change (0:Lab)∈F↔dot3 (q 0) u=1
      simpa [dot3,u,X] using (sel_pos_iff F 0 2).symm
    · change (1:Lab)∈F↔dot3 (q 1) u=1
      simpa [dot3,u] using hy1.2.symm
    · change (2:Lab)∈F↔dot3 (q 2) u=1
      simp [dot3,u,X,neg_eq_iff_eq_neg]
      exact (sel_neg_iff F 0 2 h.2.1).symm
    · change (3:Lab)∈F↔dot3 (q 3) u=1
      simp [dot3,u]
      have he:(-Y+(4:ℝ)⁻¹*Z=1)↔(-Y+Z/4=1):=by constructor <;> intro H <;> linarith
      rw [he]
      exact hy3.2.symm
    · change (4:Lab)∈F↔dot3 (q 4) u=1
      simpa [dot3,u,Z] using (sel_pos_iff F 4 5).symm
    · change (5:Lab)∈F↔dot3 (q 5) u=1
      simp [dot3,u,Z,neg_eq_iff_eq_neg]
      exact (sel_neg_iff F 4 5 h.2.2.2).symm
  have hn:u≠0:=by
    intro he
    obtain ⟨i,hi⟩:=h.1
    have H:=(labels i).mp hi
    rw [he] at H
    simp [dot3] at H
  exact ⟨h.1,u,1,hn,bound,labels⟩

/-- Exact full exposed-face label correspondence (not just numerical
facet enumeration). Each proper nonempty face contains at most one
vertex of each opposite pair and every such list is a face. -/
theorem octahedral_faces (F:Set Lab):
    (ExposedLabels p F↔Allowed F)∧(ExposedLabels q F↔Allowed F):=
  ⟨⟨p_necessary,p_sufficient⟩,⟨q_necessary,q_sufficient⟩⟩

theorem face_equiv (F:Set Lab):ExposedLabels p F↔ExposedLabels q F:=
  (octahedral_faces F).1.trans (octahedral_faces F).2.symm

#print axioms octahedral_faces
#print axioms face_equiv
end WinterW
