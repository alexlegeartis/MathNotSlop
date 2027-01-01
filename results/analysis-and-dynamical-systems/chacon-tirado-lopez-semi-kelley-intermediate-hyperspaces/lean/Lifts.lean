import Chain
namespace Spiral
open Set TopologicalSpace
noncomputable section

def low (T : NonemptyCompacts ℝ) : ℝ := sInf (T:Set ℝ)
def high (T : NonemptyCompacts ℝ) : ℝ := sSup (T:Set ℝ)

theorem low_mem (T : NonemptyCompacts ℝ) : low T∈T := T.isCompact.sInf_mem T.nonempty
theorem high_mem (T : NonemptyCompacts ℝ) : high T∈T := T.isCompact.sSup_mem T.nonempty
theorem low_le {T : NonemptyCompacts ℝ} {t : ℝ} (ht : t∈T) : low T≤t :=
  (T.isCompact.isLeast_sInf T.nonempty).2 ht
theorem le_high {T : NonemptyCompacts ℝ} {t : ℝ} (ht : t∈T) : t≤high T :=
  (T.isCompact.isGreatest_sSup T.nonempty).2 ht
theorem low_le_high (T : NonemptyCompacts ℝ) : low T≤high T := low_le (high_mem T)

def width (T : NonemptyCompacts ℝ) : ℝ := high T-low T
def mid (T : NonemptyCompacts ℝ) : ℝ := (high T+low T)/2

theorem low_diff_le (A B : NonemptyCompacts ℝ) : low A-low B≤dist A B := by
  by_contra h
  have H : dist B A<low A-low B := by rw [dist_comm]; exact lt_of_not_ge h
  obtain ⟨y,hy,hd⟩ := nc_near (low_mem B) H
  rw [Real.dist_eq,abs_lt] at hd
  linarith [low_le hy]
theorem high_diff_le (A B : NonemptyCompacts ℝ) : high A-high B≤dist A B := by
  by_contra h
  obtain ⟨y,hy,hd⟩ := nc_near (high_mem A) (lt_of_not_ge h)
  rw [Real.dist_eq,abs_lt] at hd
  linarith [le_high hy]
theorem low_lip : LipschitzWith 1 low := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor
  · have H := low_diff_le B A
    rw [dist_comm] at H
    linarith
  · exact low_diff_le A B
theorem high_lip : LipschitzWith 1 high := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor
  · have H := high_diff_le B A
    rw [dist_comm] at H
    linarith
  · exact high_diff_le A B
theorem width_cont : Continuous width := high_lip.continuous.sub low_lip.continuous
theorem mid_cont : Continuous mid := (high_lip.continuous.add low_lip.continuous).div_const 2

theorem width_bound {T : NonemptyCompacts ℝ} {x y : ℝ} (hx : x∈T) (hy : y∈T) :
    |x-y|≤width T := by
  apply abs_le.mpr
  unfold width
  constructor <;> linarith [low_le hx,low_le hy,le_high hx,le_high hy]

def liftAngle (T : NonemptyCompacts ℝ) : NonemptyCompacts Circle := T.map ang ang_cont

theorem liftAngle_mem (T : NonemptyCompacts ℝ) (z : Circle) :
    z∈liftAngle T ↔ ∃ t∈T, ang t=z := Iff.rfl

theorem ang_near_lift {x y : ℝ} (h : dist (ang x) (ang y)<eta) :
    ∃ k : ℤ, |x-y-(k:ℝ)|<eta := by
  rw [dist_eq_norm] at h
  change ‖((x:Circle)-(y:Circle))‖<eta at h
  rw [← QuotientAddGroup.mk_sub,AddCircle.norm_eq] at h
  refine ⟨round (x-y),?_⟩
  simpa using h

theorem fit_each {T : NonemptyCompacts ℝ} {a x : ℝ}
    (hfit : dist (liftAngle T) (circularArc a)<eta) (hx : x∈T) :
    ∃ k : ℤ, (k:ℝ)+a-eta<x ∧ x<(k:ℝ)+a+ell+eta := by
  obtain ⟨z,hz,hd⟩ := nc_near ((liftAngle_mem _ _).mpr ⟨x,hx,rfl⟩) hfit
  obtain ⟨y,hy,rfl⟩ := (segment_mem_interval (show a≤a+ell by norm_num [ell])).mp hz
  obtain ⟨k,hk⟩ := ang_near_lift hd
  rw [abs_lt] at hk
  exact ⟨k,by linarith [hk.1,hy.1],by linarith [hk.2,hy.2]⟩

/-- A compact collection of lifts of width at most a half-turn has a unique
winding translate whenever its angular projection is close to a full short
arc. This holds also for disconnected compact sets. -/
theorem fit_single_winding {T : NonemptyCompacts ℝ} {a : ℝ}
    (hfit : dist (liftAngle T) (circularArc a)<eta) (hw : width T≤1/2) :
    ∃ k : ℤ, (∀ x∈T, (k:ℝ)+a-eta<x ∧ x<(k:ℝ)+a+ell+eta) ∧
      |low T-((k:ℝ)+a)|≤eta ∧ |high T-((k:ℝ)+a+ell)|≤eta := by
  obtain ⟨x0,hx0⟩ := T.nonempty
  obtain ⟨k,hk1,hk2⟩ := fit_each hfit hx0
  have Hall (x : ℝ) (hx : x∈T) : (k:ℝ)+a-eta<x ∧ x<(k:ℝ)+a+ell+eta := by
    obtain ⟨j,hj1,hj2⟩ := fit_each hfit hx
    have hdist := abs_le.mp ((width_bound hx hx0).trans hw)
    have he : j=k := by
      rcases lt_trichotomy j k with hlt|he|hgt
      · have H : (j:ℝ)+1≤k := by exact_mod_cast (show j+1≤k by omega)
        unfold ell eta at *
        linarith [hdist.1]
      · exact he
      · have H : (k:ℝ)+1≤j := by exact_mod_cast (show k+1≤j by omega)
        unfold ell eta at *
        linarith [hdist.2]
    simpa [he] using And.intro hj1 hj2
  have endpoint (y : ℝ) (hy : y∈Icc a (a+ell)) :
      ∃ x∈T, |x-y-(k:ℝ)|<eta := by
    have hy' : ang y∈circularArc a :=
      (segment_mem_interval (show a≤a+ell by norm_num [ell])).mpr ⟨y,hy,rfl⟩
    have hdist : dist (circularArc a) (liftAngle T)<eta := by rwa [dist_comm]
    obtain ⟨z,hz,hzy⟩ := nc_near hy' hdist
    obtain ⟨x,hx,rfl⟩ := (liftAngle_mem _ _).mp hz
    rw [dist_comm] at hzy
    obtain ⟨j,hj⟩ := ang_near_lift hzy
    have hJ : (j:ℝ)+a-eta<x ∧ x<(j:ℝ)+a+ell+eta := by
      have H := abs_lt.mp hj
      constructor <;> linarith [H.1,H.2,hy.1,hy.2]
    have hK := Hall x hx
    have he : j=k := by
      rcases lt_trichotomy j k with hlt|he|hgt
      · have H : (j:ℝ)+1≤k := by exact_mod_cast (show j+1≤k by omega)
        unfold ell eta at *
        linarith [hJ.2,hK.1]
      · exact he
      · have H : (k:ℝ)+1≤j := by exact_mod_cast (show k+1≤j by omega)
        unfold ell eta at *
        linarith [hJ.1,hK.2]
    exact ⟨x,hx,by simpa [he] using hj⟩
  obtain ⟨x,hx,hx'⟩ := endpoint a ⟨le_rfl,by norm_num [ell]⟩
  obtain ⟨y,hy,hy'⟩ := endpoint (a+ell) ⟨by norm_num [ell],le_rfl⟩
  have hlow := (Hall _ (low_mem T)).1
  have hhigh := (Hall _ (high_mem T)).2
  refine ⟨k,Hall,abs_le.mpr ⟨by linarith,?_⟩,abs_le.mpr ⟨?_,by linarith⟩⟩
  · have H := (abs_lt.mp hx').2
    linarith [low_le hx]
  · have H := (abs_lt.mp hy').1
    linarith [le_high hy]

theorem fit_slack {T : NonemptyCompacts ℝ} {a : ℝ} (ha : a∈Param)
    (hfit : dist (liftAngle T) (circularArc a)<eta) (hw : width T≤1/2)
    (n : ℕ) (hm1 : (n:ℝ)≤mid T) (hm2 : mid T≤n+1) :
    width T≤ell+2*eta ∧ (n:ℝ)+ell/2-eta≤mid T ∧ mid T≤(n:ℝ)+1-ell/2+eta ∧
    ∀ x∈T, (n:ℝ)+a-eta<x ∧ x<(n:ℝ)+a+ell+eta := by
  obtain ⟨k,H,hlo,hhi⟩ := fit_single_winding hfit hw
  have hL := abs_le.mp hlo
  have hH := abs_le.mp hhi
  have hmidL : (k:ℝ)+a+ell/2-eta≤mid T := by unfold mid; linarith [hL.1,hH.1]
  have hmidR : mid T≤(k:ℝ)+a+ell/2+eta := by unfold mid; linarith [hL.2,hH.2]
  have hkL : (k:ℝ)<mid T := by unfold ell eta at *; linarith [ha.1]
  have hkR : mid T<(k:ℝ)+1 := by have ha' := ha.2; unfold ell eta at *; linarith
  have he : k=(n:ℤ) := by
    rcases lt_trichotomy k (n:ℤ) with hl|he|hg
    · have H : (k:ℝ)+1≤n := by exact_mod_cast (show k+1≤(n:ℤ) by omega)
      linarith
    · exact he
    · have H : (n:ℝ)+1≤k := by exact_mod_cast (show (n:ℤ)+1≤k by omega)
      linarith
  rw [he,Int.cast_natCast] at hL hH hmidL hmidR H
  refine ⟨by unfold width; linarith [hL.1,hH.2],by linarith [ha.1],by linarith [ha.2],H⟩

#print axioms fit_single_winding
#print axioms fit_slack
end
end Spiral
