import Certificate
noncomputable section
namespace Wichiramala

def vmax (f:Fin 4→ℝ):ℝ := max (max (f 0) (f 1)) (max (f 2) (f 3))
lemma le_vmax (f:Fin 4→ℝ) (i:Fin 4):f i≤vmax f:=by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
lemma max_either (a b:ℝ):max a b=a∨max a b=b:=by
  rcases le_total a b with h|h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)
lemma vmax_attained (f:Fin 4→ℝ):∃ i:Fin 4,vmax f=f i:=by
  unfold vmax
  rcases max_either (max (f 0) (f 1)) (max (f 2) (f 3)) with H|H
  · rcases max_either (f 0) (f 1) with J|J
    · exact ⟨0,H.trans J⟩
    · exact ⟨1,H.trans J⟩
  · rcases max_either (f 2) (f 3) with J|J
    · exact ⟨2,H.trans J⟩
    · exact ⟨3,H.trans J⟩

def h0 (e:Pt):ℝ := vmax (fun i=>n0 (rot e (v i)))
def h1 (e:Pt):ℝ := vmax (fun i=>n1 (rot e (v i)))
def h2 (e:Pt):ℝ := vmax (fun i=>n2 (rot e (v i)))
def h3 (e:Pt):ℝ := vmax (fun i=>n3 (rot e (v i)))
def gA (e:Pt):ℝ := 2*h0 e+h1 e+h2 e
def gB (e:Pt):ℝ := ((p+q)*h0 e+p*h1 e+h3 e)/c
def obstruction (e:Pt):ℝ := max (gA e) (gB e)

lemma h0_bound (e:Pt) (i:Fin 4):n0 (rot e (v i))≤h0 e:=le_vmax (fun j=>n0 (rot e (v j))) i
lemma h1_bound (e:Pt) (i:Fin 4):n1 (rot e (v i))≤h1 e:=le_vmax (fun j=>n1 (rot e (v j))) i
lemma h2_bound (e:Pt) (i:Fin 4):n2 (rot e (v i))≤h2 e:=le_vmax (fun j=>n2 (rot e (v j))) i
lemma h3_bound (e:Pt) (i:Fin 4):n3 (rot e (v i))≤h3 e:=le_vmax (fun j=>n3 (rot e (v j))) i

lemma formA_le_support (e:Pt) (i j k:Fin 4):formA i j k e≤gA e:=by
  unfold formA gA
  linarith [h0_bound e i,h1_bound e j,h2_bound e k]

lemma formB_le_support (e:Pt) (i j k:Fin 4):formB i j k e≤gB e:=by
  unfold formB gB
  apply div_le_div_of_nonneg_right _ c_pos.le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h0_bound e i) (add_nonneg p_pos.le q_pos.le))
    (mul_le_mul_of_nonneg_left (h1_bound e j) p_pos.le)) (h3_bound e k)

theorem translation_iff (e:Pt):(∃ t:Pt,Fits e t)↔obstruction e≤1:=by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,hi⟩:=vmax_attained (fun i=>n0 (rot e (v i)))
    obtain ⟨j,hj⟩:=vmax_attained (fun i=>n1 (rot e (v i)))
    obtain ⟨k,hk⟩:=vmax_attained (fun i=>n2 (rot e (v i)))
    obtain ⟨l,hl⟩:=vmax_attained (fun i=>n3 (rot e (v i)))
    unfold obstruction gA gB h0 h1 h2 h3
    rw [hi,hj,hk,hl]
    exact max_le (fits_formA h i j k) (fits_formB h i j l)
  · intro h
    obtain ⟨HA,HB⟩:=max_le_iff.mp h
    refine ⟨(h0 e+h1 e,h0 e),?_⟩
    intro i
    have H0:=h0_bound e i
    have H1:=h1_bound e i
    have H2:=h2_bound e i
    have H3:=h3_bound e i
    unfold gA at HA
    unfold gB at HB
    have Htop:= (div_le_iff₀ c_pos).mp HB
    unfold n0 at H0
    unfold n1 at H1
    unfold n2 at H2
    unfold n3 at H3
    change -(h0 e+(rot e (v i)).2)≤0 ∧
      (h0 e+(rot e (v i)).2)-(h0 e+h1 e+(rot e (v i)).1)≤0 ∧
      (h0 e+(rot e (v i)).2)+(h0 e+h1 e+(rot e (v i)).1)≤1 ∧
      p*(h0 e+h1 e+(rot e (v i)).1)+q*(h0 e+(rot e (v i)).2)≤c
    exact ⟨by linarith,by linarith,by linarith,by nlinarith only [Htop,H3]⟩

theorem uniform_support_obstruction (e:Pt) (he:Unit e):margin<obstruction e:=by
  rcases uniform_margin e he with ⟨i,j,k,h⟩|⟨i,j,k,h⟩
  · exact lt_of_lt_of_le h ((formA_le_support e i j k).trans (le_max_left _ _))
  · exact lt_of_lt_of_le h ((formB_le_support e i j k).trans (le_max_right _ _))

end Wichiramala
