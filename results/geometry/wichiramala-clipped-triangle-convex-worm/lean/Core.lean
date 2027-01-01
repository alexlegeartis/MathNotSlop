import Mathlib.Tactic
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace Wichiramala

abbrev Pt := ℝ×ℝ

def a : ℝ := 438925/1000000
def p : ℝ := a-1/3
def q : ℝ := 1-a-1/3
def c : ℝ := a/3
lemma p_pos : 0<p := by norm_num [p,a]
lemma q_pos : 0<q := by norm_num [q,a]
lemma c_pos : 0<c := by norm_num [c,a]
lemma pq : p+q=1/3 := by unfold p q; ring

def v (i:Fin 4):Pt :=
  if i=0 then (0,0) else if i=1 then (119/2900,1008/2900)
  else if i=2 then (989/2900,1008/2900) else (1108/2900,0)

def Cut (z:Pt):Prop := -z.2≤0 ∧ z.2-z.1≤0 ∧ z.2+z.1≤1 ∧ p*z.1+q*z.2≤c

def rot (e z:Pt):Pt := (e.1*z.1-e.2*z.2,e.2*z.1+e.1*z.2)
def place (e t z:Pt):Pt := (t.1+(rot e z).1,t.2+(rot e z).2)
def Fits (e t:Pt):Prop := ∀ i:Fin 4,Cut (place e t (v i))

def n0 (z:Pt):ℝ := -z.2
def n1 (z:Pt):ℝ := z.2-z.1
def n2 (z:Pt):ℝ := z.2+z.1
def n3 (z:Pt):ℝ := p*z.1+q*z.2

-- Each choice of three vertices gives a necessary translation-free linear
-- inequality. This retains the support-max criterion without evaluating maxima.
def formA (i j k:Fin 4) (e:Pt):ℝ :=
  2*n0 (rot e (v i))+n1 (rot e (v j))+n2 (rot e (v k))
def formB (i j k:Fin 4) (e:Pt):ℝ :=
  ((p+q)*n0 (rot e (v i))+p*n1 (rot e (v j))+n3 (rot e (v k)))/c

lemma fits_formA {e t:Pt} (h:Fits e t) (i j k:Fin 4):formA i j k e≤1:=by
  have H0: n0 (rot e (v i))≤t.2:=by
    have H:-(t.2+(rot e (v i)).2)≤0:=(h i).1
    unfold n0; linarith
  have H1: n1 (rot e (v j))≤t.1-t.2:=by
    have H:(t.2+(rot e (v j)).2)-(t.1+(rot e (v j)).1)≤0:=(h j).2.1
    unfold n1; linarith
  have H2: n2 (rot e (v k))≤1-t.1-t.2:=by
    have H:(t.2+(rot e (v k)).2)+(t.1+(rot e (v k)).1)≤1:=(h k).2.2.1
    unfold n2; linarith
  unfold formA; linarith

lemma fits_formB {e t:Pt} (h:Fits e t) (i j k:Fin 4):formB i j k e≤1:=by
  have H0: n0 (rot e (v i))≤t.2:=by
    have H:-(t.2+(rot e (v i)).2)≤0:=(h i).1
    unfold n0; linarith
  have H1: n1 (rot e (v j))≤t.1-t.2:=by
    have H:(t.2+(rot e (v j)).2)-(t.1+(rot e (v j)).1)≤0:=(h j).2.1
    unfold n1; linarith
  have H3: n3 (rot e (v k))≤c-p*t.1-q*t.2:=by
    have H:p*(t.1+(rot e (v k)).1)+q*(t.2+(rot e (v k)).2)≤c:=(h k).2.2.2
    unfold n3; linarith
  have h0:=mul_le_mul_of_nonneg_left H0 (add_nonneg p_pos.le q_pos.le)
  have h1:=mul_le_mul_of_nonneg_left H1 p_pos.le
  unfold formB
  apply (div_le_iff₀ c_pos).mpr
  linarith

def turn (j:Fin 4) (e:Pt):Pt :=
  if j=0 then e else if j=1 then (-e.2,e.1)
  else if j=2 then (-e.1,-e.2) else (e.2,-e.1)

lemma formA_linear (r i j k:Fin 4) (e:Pt):
    formA i j k (turn r e)=formA i j k (turn r (1,0))*e.1+formA i j k (turn r (0,1))*e.2:=by
  fin_cases r <;> simp [turn,formA,n0,n1,n2,rot] <;> ring
lemma formB_linear (r i j k:Fin 4) (e:Pt):
    formB i j k (turn r e)=formB i j k (turn r (1,0))*e.1+formB i j k (turn r (0,1))*e.2:=by
  fin_cases r <;> simp [turn,formB,n0,n1,n3,rot,div_eq_mul_inv] <;> ring

def param (t:ℝ):Pt := ((1-t^2)/(1+t^2),2*t/(1+t^2))
def Unit (e:Pt):Prop := e.1^2+e.2^2=1

lemma param_nonneg_quarter {x y:ℝ} (hx:0≤x) (hy:0≤y) (h:x^2+y^2=1):
    ∃ t:ℝ,0≤t∧t≤1∧param t=(x,y):=by
  let t:=y/(1+x)
  have hd:0<1+x:=by linarith
  have ht:0≤t:=div_nonneg hy hd.le
  have hy1:y≤1:=by nlinarith
  have ht1:t≤1:=(div_le_one hd).mpr (by linarith)
  refine ⟨t,ht,ht1,?_⟩
  apply Prod.ext
  · change (1-t^2)/(1+t^2)=x
    apply (div_eq_iff (by positivity : 1+t^2≠0)).mpr
    unfold t
    field_simp [hd.ne']
    nlinarith [congrArg (fun z:ℝ=>x*z) h]
  · change 2*t/(1+t^2)=y
    apply (div_eq_iff (by positivity : 1+t^2≠0)).mpr
    unfold t
    field_simp [hd.ne']
    nlinarith [congrArg (fun z:ℝ=>y*z) h]

lemma quarter_cover (e:Pt) (h:Unit e):∃ r:Fin 4,∃ t:ℝ,0≤t∧t≤1∧turn r (param t)=e:=by
  rcases e with ⟨x,y⟩
  change x^2+y^2=1 at h
  by_cases hx:0≤x <;> by_cases hy:0≤y
  · obtain ⟨t,ht,ht1,he⟩:=param_nonneg_quarter hx hy h
    exact ⟨0,t,ht,ht1,by simpa [turn] using he⟩
  · obtain ⟨t,ht,ht1,he⟩:=param_nonneg_quarter (show 0≤-y by linarith) hx (by nlinarith : (-y)^2+x^2=1)
    exact ⟨3,t,ht,ht1,by simp [turn,he]⟩
  · obtain ⟨t,ht,ht1,he⟩:=param_nonneg_quarter hy (show 0≤-x by linarith) (by nlinarith : y^2+(-x)^2=1)
    exact ⟨1,t,ht,ht1,by simp [turn,he]⟩
  · obtain ⟨t,ht,ht1,he⟩:=param_nonneg_quarter (show 0≤-x by linarith) (show 0≤-y by linarith) (by nlinarith : (-x)^2+(-y)^2=1)
    exact ⟨2,t,ht,ht1,by simp [turn,he]⟩

end Wichiramala
