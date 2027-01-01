import Core
noncomputable section
namespace Wichiramala

def margin : ℝ := 501/500
def quad (A B t:ℝ):ℝ := A*(1-t^2)+2*B*t-margin*(1+t^2)

-- A concave quadratic is positive between two positive endpoints.
lemma quad_pos_interval {A B l r t:ℝ} (hA:0≤A+margin)
    (hlr:l<r) (hl:l≤t) (hr:t≤r) (hleft:0<quad A B l) (hright:0<quad A B r):
    0<quad A B t:=by
  have he:(r-l)*quad A B t=(r-t)*quad A B l+(t-l)*quad A B r+
      (A+margin)*(r-l)*(t-l)*(r-t):=by unfold quad; ring
  have hsum:0<(r-t)*quad A B l+(t-l)*quad A B r:=by
    rcases eq_or_lt_of_le hl with H|H
    · subst t
      simp only [sub_self,zero_mul,add_zero]
      exact mul_pos (sub_pos.mpr hlr) hleft
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) hleft.le)
        (mul_pos (sub_pos.mpr H) hright)
  have hterm:0≤(A+margin)*(r-l)*(t-l)*(r-t):=by positivity
  have hh:0<(r-l)*quad A B t:=he ▸ (add_pos_of_pos_of_nonneg hsum hterm)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hlr.le)

lemma param_gt {A B t:ℝ} (h:0<quad A B t):margin<A*(param t).1+B*(param t).2:=by
  have hd:0<1+t^2:=by positivity
  change margin<A*((1-t^2)/(1+t^2))+B*(2*t/(1+t^2))
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  apply (lt_div_iff₀ hd).mpr
  unfold quad at h
  linarith

def Aa (r i j k:Fin 4):ℝ := formA i j k (turn r (1,0))
def Ab (r i j k:Fin 4):ℝ := formA i j k (turn r (0,1))
def Ba (r i j k:Fin 4):ℝ := formB i j k (turn r (1,0))
def Bb (r i j k:Fin 4):ℝ := formB i j k (turn r (0,1))

lemma A_interval (r i j k:Fin 4) {l h:ℝ}
    (hA:0≤Aa r i j k+margin) (hlh:l<h)
    (hleft:0<quad (Aa r i j k) (Ab r i j k) l)
    (hright:0<quad (Aa r i j k) (Ab r i j k) h)
    {t:ℝ} (hl:l≤t) (hr:t≤h):margin<formA i j k (turn r (param t)):=by
  rw [formA_linear]
  exact param_gt (quad_pos_interval hA hlh hl hr hleft hright)

lemma B_interval (r i j k:Fin 4) {l h:ℝ}
    (hA:0≤Ba r i j k+margin) (hlh:l<h)
    (hleft:0<quad (Ba r i j k) (Bb r i j k) l)
    (hright:0<quad (Ba r i j k) (Bb r i j k) h)
    {t:ℝ} (hl:l≤t) (hr:t≤h):margin<formB i j k (turn r (param t)):=by
  rw [formB_linear]
  exact param_gt (quad_pos_interval hA hlh hl hr hleft hright)

-- Eleven rational rows. Every inequality is normalized and checked by
-- norm_num (kernel proof terms), not native evaluation.
lemma row01 {t:ℝ} (hl:0≤t) (hr:t≤56/100):
    margin<formB 0 1 2 (turn 0 (param t)):=by
  apply B_interval 0 0 1 2 (l:=0) (h:=56/100) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row02 {t:ℝ} (hl:56/100≤t) (hr:t≤1):
    margin<formA 0 2 3 (turn 0 (param t)):=by
  apply A_interval 0 0 2 3 (l:=56/100) (h:=1) <;>
    first | exact hl | exact hr | norm_num [Aa,Ab,formA,turn,rot,n0,n1,n2,v,quad,margin,Fin.ext_iff]
lemma row11 {t:ℝ} (hl:0≤t) (hr:t≤11/100):
    margin<formB 0 2 3 (turn 1 (param t)):=by
  apply B_interval 1 0 2 3 (l:=0) (h:=11/100) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row12 {t:ℝ} (hl:11/100≤t) (hr:t≤1/2):
    margin<formB 1 2 3 (turn 1 (param t)):=by
  apply B_interval 1 1 2 3 (l:=11/100) (h:=1/2) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row13 {t:ℝ} (hl:1/2≤t) (hr:t≤1):
    margin<formA 1 3 0 (turn 1 (param t)):=by
  apply A_interval 1 1 3 0 (l:=1/2) (h:=1) <;>
    first | exact hl | exact hr | norm_num [Aa,Ab,formA,turn,rot,n0,n1,n2,v,quad,margin,Fin.ext_iff]
lemma row21 {t:ℝ} (hl:0≤t) (hr:t≤54/100):
    margin<formB 2 3 0 (turn 2 (param t)):=by
  apply B_interval 2 2 3 0 (l:=0) (h:=54/100) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row22 {t:ℝ} (hl:54/100≤t) (hr:t≤69/100):
    margin<formB 2 0 0 (turn 2 (param t)):=by
  apply B_interval 2 2 0 0 (l:=54/100) (h:=69/100) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row23 {t:ℝ} (hl:69/100≤t) (hr:t≤95/100):
    margin<formA 2 0 1 (turn 2 (param t)):=by
  apply A_interval 2 2 0 1 (l:=69/100) (h:=95/100) <;>
    first | exact hl | exact hr | norm_num [Aa,Ab,formA,turn,rot,n0,n1,n2,v,quad,margin,Fin.ext_iff]
lemma row24 {t:ℝ} (hl:95/100≤t) (hr:t≤1):
    margin<formA 3 0 1 (turn 2 (param t)):=by
  apply A_interval 2 3 0 1 (l:=95/100) (h:=1) <;>
    first | exact hl | exact hr | norm_num [Aa,Ab,formA,turn,rot,n0,n1,n2,v,quad,margin,Fin.ext_iff]
lemma row31 {t:ℝ} (hl:0≤t) (hr:t≤59/100):
    margin<formB 3 0 1 (turn 3 (param t)):=by
  apply B_interval 3 3 0 1 (l:=0) (h:=59/100) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]
lemma row32 {t:ℝ} (hl:59/100≤t) (hr:t≤1):
    margin<formB 3 1 2 (turn 3 (param t)):=by
  apply B_interval 3 3 1 2 (l:=59/100) (h:=1) <;>
    first | exact hl | exact hr | norm_num [Ba,Bb,formB,turn,rot,n0,n1,n3,v,p,q,c,a,quad,margin,Fin.ext_iff]

lemma all_margin (r:Fin 4) {t:ℝ} (ht:0≤t) (ht1:t≤1):
    (∃ i j k:Fin 4,margin<formA i j k (turn r (param t)))∨
    (∃ i j k:Fin 4,margin<formB i j k (turn r (param t))):=by
  fin_cases r
  · by_cases H:t≤56/100
    · exact Or.inr ⟨0,1,2,row01 ht H⟩
    · exact Or.inl ⟨0,2,3,row02 (le_of_not_ge H) ht1⟩
  · by_cases H:t≤11/100
    · exact Or.inr ⟨0,2,3,row11 ht H⟩
    · by_cases J:t≤1/2
      · exact Or.inr ⟨1,2,3,row12 (le_of_not_ge H) J⟩
      · exact Or.inl ⟨1,3,0,row13 (le_of_not_ge J) ht1⟩
  · by_cases H:t≤54/100
    · exact Or.inr ⟨2,3,0,row21 ht H⟩
    · by_cases J:t≤69/100
      · exact Or.inr ⟨2,0,0,row22 (le_of_not_ge H) J⟩
      · by_cases K:t≤95/100
        · exact Or.inl ⟨2,0,1,row23 (le_of_not_ge J) K⟩
        · exact Or.inl ⟨3,0,1,row24 (le_of_not_ge K) ht1⟩
  · by_cases H:t≤59/100
    · exact Or.inr ⟨3,0,1,row31 ht H⟩
    · exact Or.inr ⟨3,1,2,row32 (le_of_not_ge H) ht1⟩

theorem uniform_margin (e:Pt) (hu:Unit e):
    (∃ i j k:Fin 4,margin<formA i j k e)∨(∃ i j k:Fin 4,margin<formB i j k e):=by
  obtain ⟨r,t,ht,ht1,he⟩:=quarter_cover e hu
  rw [←he]; exact all_margin r ht ht1

theorem no_fit (e t:Pt) (hu:Unit e):¬Fits e t:=by
  intro hf
  rcases uniform_margin e hu with ⟨i,j,k,h⟩|⟨i,j,k,h⟩
  · have hh:=fits_formA hf i j k
    unfold margin at h; linarith
  · have hh:=fits_formB hf i j k
    unfold margin at h; linarith

end Wichiramala
