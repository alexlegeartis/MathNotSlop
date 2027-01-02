import Result
namespace Langi
namespace Data
variable (D : Data)
noncomputable def foot (x p d : V) : V := p + D.par (x-p) d • d
lemma foot_line {x p d : V} (hd : d≠0) (t : ℝ) :
    D.F (x-D.foot x p d)≤D.F (x-(p+t•d)) := by
  have H := D.projection_min (x:=x-p) hd t
  unfold foot
  have e1 : x-(p+D.par (x-p) d•d)=x-p-D.par (x-p) d•d := by abel
  have e2 : x-(p+t•d)=x-p-t•d := by abel
  rwa [e1,e2]
lemma foot_line_unique {x p d : V} (hd : d≠0) (t : ℝ)
    (h : ∀ s : ℝ, D.F (x-(p+t•d))≤D.F (x-(p+s•d))) :
    p+t•d=D.foot x p d := by
  have eq : t=D.par (x-p) d := by
    apply D.projection_unique hd
    intro s
    have H := h s
    simpa only [show x-(p+t•d)=x-p-t•d by abel,show x-(p+s•d)=x-p-s•d by abel] using H
  rw [eq]; rfl
def GoodAt (a b c : V) : Prop :=
  det (b-a) (c-a) ≠ 0 ∧ D.par (a-b) (c-b) ∈ Set.Ioo (0:ℝ) 1 ∧
  D.par (b-a) (c-a) ∈ Set.Ioo (0:ℝ) 1 ∧ D.par (c-a) (b-a) ∈ Set.Ioo (0:ℝ) 1
def SameSide (h r s d : V) : Prop := 0 < det d (r-h) * det d (s-h)
lemma side_shift (a h r s d : V) :
    SameSide (a+h) (a+r) (a+s) d ↔ SameSide h r s d := by
  unfold SameSide
  rw [show a+r-(a+h)=r-h by abel,show a+s-(a+h)=s-h by abel]
lemma good_same_side {b c : V} (h : D.Good b c) :
    SameSide (D.ha b c) (D.hb b c) (D.hc b c) (c-b) ∧
    SameSide (D.hb b c) (D.ha b c) (D.hc b c) c ∧
    SameSide (D.hc b c) (D.ha b c) (D.hb b c) b := by
  obtain ⟨hd,ha,hb,hc⟩ := h
  have H (r s : ℝ) (hr : 0<r) (hs : 0<s) : 0 < (r*det b c)*(s*det b c) := by
    have H' : (r*det b c)*(s*det b c) = (r*s)*(det b c)^2 := by ring
    rw [H']; exact mul_pos (mul_pos hr hs) (sq_pos_of_ne_zero hd)
  have eA1 : det (c-b) (D.hb b c-D.ha b c)=(1-D.bc b c)*det b c := by
    unfold Langi.Data.hb Langi.Data.ha det; simp; ring
  have eA2 : det (c-b) (D.hc b c-D.ha b c)=(1-D.cb b c)*det b c := by
    unfold Langi.Data.hc Langi.Data.ha det; simp; ring
  have eB1 : det c (D.ha b c-D.hb b c)= -(1-D.ba b c)*det b c := by
    unfold Langi.Data.ha Langi.Data.hb det; simp; ring
  have eB2 : det c (D.hc b c-D.hb b c)= -D.cb b c*det b c := by
    unfold Langi.Data.hc Langi.Data.hb det; simp; ring
  have eC1 : det b (D.ha b c-D.hc b c)=D.ba b c*det b c := by
    unfold Langi.Data.ha Langi.Data.hc det; simp; ring
  have eC2 : det b (D.hb b c-D.hc b c)=D.bc b c*det b c := by
    unfold Langi.Data.hb Langi.Data.hc det; simp; ring
  unfold SameSide
  refine ⟨?_,?_,?_⟩
  · rw [eA1,eA2]
    exact H _ _ (sub_pos.mpr hb.2) (sub_pos.mpr hc.2)
  · rw [eB1,eB2]
    have E : (-(1-D.ba b c)*det b c)*(-D.cb b c*det b c)=((1-D.ba b c)*det b c)*(D.cb b c*det b c) := by ring
    rw [E]
    exact H _ _ (sub_pos.mpr ha.2) hc.1
  · rw [eC1,eC2]
    exact H _ _ ha.1 hb.1
def BounceAt (h r s d : V) : Prop :=
  HasDerivAt (fun t : ℝ => D.F (r-(h-t•d))+D.F (s-(h-t•d))) 0 0
def CriticalAt (a b c : V) : Prop :=
  D.BounceAt (D.foot a b (c-b)) (D.foot b a (c-a)) (D.foot c a (b-a)) (c-b) ∧
  D.BounceAt (D.foot b a (c-a)) (D.foot a b (c-b)) (D.foot c a (b-a)) (c-a) ∧
  D.BounceAt (D.foot c a (b-a)) (D.foot a b (c-b)) (D.foot b a (c-a)) (b-a)
lemma goodAt_iff (a b c : V) : D.GoodAt a b c ↔ D.Good (b-a) (c-a) := by
  unfold GoodAt Good ba bc cb
  rw [show -(b-a)=a-b by abel,show c-a-(b-a)=c-b by abel]
lemma footA_shift (a b c : V) : D.foot a b (c-b)=a+D.ha (b-a) (c-a) := by
  unfold foot ha ba
  rw [show -(b-a)=a-b by abel,show c-a-(b-a)=c-b by abel]
  abel
lemma footB_shift (a b c : V) : D.foot b a (c-a)=a+D.hb (b-a) (c-a) := rfl
lemma footC_shift (a b c : V) : D.foot c a (b-a)=a+D.hc (b-a) (c-a) := rfl
lemma bounce_shift (a h r s d : V) :
    D.BounceAt (a+h) (a+r) (a+s) d ↔
      HasDerivAt (fun t : ℝ => D.F (r-h+t•d)+D.F (s-h+t•d)) 0 0 := by
  unfold BounceAt
  have E : (fun t : ℝ => D.F (a+r-(a+h-t•d))+D.F (a+s-(a+h-t•d))) =
      fun t : ℝ => D.F (r-h+t•d)+D.F (s-h+t•d) := by
    funext t
    rw [show a+r-(a+h-t•d)=r-h+t•d by abel,show a+s-(a+h-t•d)=s-h+t•d by abel]
  rw [E]
lemma goodAt_same_side {a b c : V} (h : D.GoodAt a b c) :
    SameSide (D.foot a b (c-b)) (D.foot b a (c-a)) (D.foot c a (b-a)) (c-b) ∧
    SameSide (D.foot b a (c-a)) (D.foot a b (c-b)) (D.foot c a (b-a)) (c-a) ∧
    SameSide (D.foot c a (b-a)) (D.foot a b (c-b)) (D.foot b a (c-a)) (b-a) := by
  rw [D.footA_shift,D.footB_shift,D.footC_shift,side_shift,side_shift,side_shift]
  rw [←show c-a-(b-a)=c-b by abel]
  exact D.good_same_side ((D.goodAt_iff a b c).mp h)
lemma criticalAt_iff (a b c : V) : D.CriticalAt a b c ↔ D.Critical (b-a) (c-a) := by
  unfold CriticalAt Critical
  rw [D.footA_shift,D.footB_shift,D.footC_shift]
  rw [show c-a-(b-a)=c-b by abel]
  rw [D.bounce_shift,D.bounce_shift,D.bounce_shift]
def AllPedalProperty : Prop := ∀ a b c, D.GoodAt a b c → D.CriticalAt a b c
lemma allPedal_iff : D.AllPedalProperty ↔ D.PedalProperty := by
  constructor
  · intro h b c hn
    have hh : D.GoodAt 0 b c := (D.goodAt_iff 0 b c).mpr (by simpa only [sub_zero] using hn)
    have H := (D.criticalAt_iff 0 b c).mp (h 0 b c hh)
    simpa only [sub_zero] using H
  · intro h a b c hh
    exact (D.criticalAt_iff a b c).mpr (h (b-a) (c-a) ((D.goodAt_iff a b c).mp hh))
end Data
theorem langi_pedal_all (john : PlanarJohn.JohnInput) (D : Data) :
    D.AllPedalProperty ↔ Elliptical D :=
  D.allPedal_iff.trans (langi_pedal john D)
end Langi
