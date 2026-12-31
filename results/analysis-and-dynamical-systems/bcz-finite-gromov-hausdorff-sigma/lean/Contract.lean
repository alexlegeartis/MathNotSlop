import GH
import Labels
import Mathlib.Topology.MetricSpace.Lipschitz
noncomputable section
open Finset Set Function Filter
open scoped Topology
namespace BCZ

abbrev Time := Set.Icc (0:ℝ) 1
def time0 : Time := ⟨0,by norm_num⟩
def time1 : Time := ⟨1,by norm_num⟩

abbrev LocalBall (A:Code) (r:ℝ) := Metric.ball (mkGH A) r

structure LocalData (A:Code) (r:ℝ) where
  sep : A.D.Separating
  pos : 0<r
  gap : Gap A.D r

def localRadius {A:Code} {r:ℝ} (y:LocalBall A r) : ℝ :=
  (dist (y:GH) (mkGH A)+r)/2

theorem localRadius_lt {A:Code} {r:ℝ} (y:LocalBall A r) : localRadius y<r := by
  have H := y.property
  change dist (y:GH) (mkGH A)<r at H
  unfold localRadius; linarith

theorem localLabel_exists {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) :
    ∃ f:Fin (Rep (y:GH)).n→Fin A.n, Label A.D (Rep (y:GH)).D (localRadius y) f := by
  have hpos : 0<localRadius y := by unfold localRadius; linarith [dist_nonneg (x:=(y:GH)) (y:=mkGH A),L.pos]
  have hgap : Gap A.D (localRadius y) := by
    intro a b c d h
    linarith [L.gap a b c d h,localRadius_lt y]
  obtain ⟨R,hr⟩ := (mkGH_near_iff (Rep (y:GH)) A (localRadius y)).mp (by
    rw [mkGH_Rep]
    have H := y.property
    change dist (y:GH) (mkGH A)<r at H
    unfold localRadius; linarith)
  exact label_of_corr L.sep hpos hgap R hr

def locLabel {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) : Fin (Rep (y:GH)).n→Fin A.n :=
  Classical.choose (localLabel_exists L y)

theorem locLabel_spec {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) :
    Label A.D (Rep (y:GH)).D (localRadius y) (locLabel L y) :=
  Classical.choose_spec (localLabel_exists L y)

theorem locLabel_relaxed {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) :
    Label A.D (Rep (y:GH)).D r (locLabel L y) := by
  refine ⟨(locLabel_spec L y).1,?_⟩
  intro a b
  linarith [(locLabel_spec L y).2 a b,localRadius_lt y]

def locCode {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) (u:Time) : Code :=
  (Rep (y:GH)).mix (A.D.pull (locLabel L y)) u.val u.property.1 u.property.2

theorem loc_inside {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) (u:Time) :
    mkGH (locCode L y u) ∈ LocalBall A r := by
  change dist (mkGH (locCode L y u)) (mkGH A)<r
  rw [mkGH_dist]
  have H := rawGH_le (X:=locCode L y u) (Y:=A) (Corr.graph (locLabel L y) (locLabel_spec L y).1)
  have H' := mix_to_center (locLabel_spec L y) u.val u.property.1 u.property.2
  have hpos : 0<localRadius y := by unfold localRadius; linarith [dist_nonneg (x:=(y:GH)) (y:=mkGH A),L.pos]
  have H'' := mul_le_mul_of_nonneg_right (show 1-u.val≤1 by linarith [u.property.1]) (show 0≤2*localRadius y by linarith)
  change (Corr.graph (locLabel L y) (locLabel_spec L y).1).distortion (locCode L y u).D A.D≤(1-u.val)*(2*localRadius y) at H'
  rw [one_mul] at H''
  exact (H.trans (div_le_div_of_nonneg_right (H'.trans H'') (by norm_num))).trans_lt (by linarith [localRadius_lt y])

def locContract {A:Code} {r:ℝ} (L:LocalData A r) (p:LocalBall A r×Time) : LocalBall A r :=
  ⟨mkGH (locCode L p.1 p.2),loc_inside L p.1 p.2⟩

theorem locContract_zero {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) :
    locContract L (y,time0)=y := by
  apply Subtype.ext
  change mkGH (locCode L y time0)=(y:GH)
  have h : locCode L y time0=Rep (y:GH) := by
    unfold locCode time0 Code.mix
    rw [PD.mix_zero]
  rw [h,mkGH_Rep]

theorem locContract_one {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r) :
    (locContract L (y,time1):GH)=mkGH A := by
  change mkGH (locCode L y time1)=mkGH A
  apply (mkGH_eq_iff _ _).mpr
  refine ⟨Corr.graph (locLabel L y) (locLabel_spec L y).1,?_⟩
  have H := mix_to_center (locLabel_spec L y) 1 (by norm_num) (by norm_num)
  change _ ≤ (1-(1:ℝ))*(2*localRadius y) at H
  simp only [sub_self,zero_mul] at H
  exact le_antisymm H (Corr.dis_nonneg (locCode L y time1).D A.D _)

theorem locContract_sameTime {A:Code} {r:ℝ} (L:LocalData A r) (y z:LocalBall A r)
    (u:Time) (h:dist (y:GH) (z:GH)≤r/2) :
    dist (locContract L (y,u):GH) (locContract L (z,u):GH)≤dist (y:GH) (z:GH) := by
  obtain ⟨R,hr⟩ := rawGH_minimum (Rep (y:GH)) (Rep (z:GH))
  have he : rawGH (Rep (y:GH)) (Rep (z:GH))=dist (y:GH) (z:GH) := by rw [← mkGH_dist,mkGH_Rep,mkGH_Rep]
  have hR : R.distortion (Rep (y:GH)).D (Rep (z:GH)).D≤r := by linarith
  have H := mix_labels_dis_le L.gap (locLabel_relaxed L y) (locLabel_relaxed L z) R hR u.val u.property.1 u.property.2
  have H' := rawGH_le (X:=locCode L y u) (Y:=locCode L z u) R
  change dist (mkGH (locCode L y u)) (mkGH (locCode L z u))≤_
  rw [mkGH_dist]
  have H'' := mul_le_mul_of_nonneg_right (show 1-u.val≤1 by linarith [u.property.1]) (R.dis_nonneg (Rep (y:GH)).D (Rep (z:GH)).D)
  change R.distortion (locCode L y u).D (locCode L z u).D≤(1-u.val)*R.distortion (Rep (y:GH)).D (Rep (z:GH)).D at H
  rw [one_mul] at H''
  linarith

theorem locContract_samePoint {A:Code} {r:ℝ} (L:LocalData A r) (y:LocalBall A r)
    (u v:Time) :
    dist (locContract L (y,u):GH) (locContract L (y,v):GH)≤r*|u.val-v.val| := by
  have H := mix_time_dis_le (locLabel_relaxed L y) u.val v.val u.property.1 u.property.2 v.property.1 v.property.2
  have H' := rawGH_le (X:=locCode L y u) (Y:=locCode L y v) (Corr.graph id surjective_id)
  change dist (mkGH (locCode L y u)) (mkGH (locCode L y v))≤_
  rw [mkGH_dist]
  change (Corr.graph id surjective_id).distortion (locCode L y u).D (locCode L y v).D≤|u.val-v.val| * (2*r) at H
  exact H'.trans ((div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤2)).trans (by ring_nf; rfl))

theorem locContract_continuous {A:Code} {r:ℝ} (L:LocalData A r) :
    Continuous (locContract L) := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  refine ⟨min (r/2) (ε/(r+1)),lt_min (by linarith [L.pos]) (div_pos hε (by linarith [L.pos])),?_⟩
  intro q hq
  rw [Prod.dist_eq] at hq
  have hq1 : dist (q.1:GH) (p.1:GH)<min (r/2) (ε/(r+1)) :=
    (le_max_left _ _).trans_lt hq
  have hq2 : |q.2.val-p.2.val|<min (r/2) (ε/(r+1)) := by
    exact (le_max_right _ _).trans_lt hq
  have hs := locContract_sameTime L q.1 p.1 q.2 (hq1.trans_le (min_le_left _ _)).le
  have ht := locContract_samePoint L p.1 q.2 p.2
  change dist (locContract L q:GH) (locContract L p:GH)<ε
  have H := dist_triangle (locContract L q:GH) (locContract L (p.1,q.2):GH) (locContract L p:GH)
  have H' := mul_lt_mul_of_pos_left (hq2.trans_le (min_le_right _ _)) L.pos
  have hpos : 0<r+1 := by linarith [L.pos]
  have he : ε/(r+1)+r*(ε/(r+1))=ε := by field_simp; ring
  linarith [hq1.trans_le (min_le_right _ _)]

-- Every sufficiently small ball has a continuous contraction within itself.
theorem arbitrarily_small_contractible_balls (x:GH) (ε:ℝ) (hε:0<ε) :
    ∃ (r:ℝ),0<r∧r≤ε∧
      ∃ H : Metric.ball x r × Time → Metric.ball x r,
        Continuous H ∧ (∀ y,H (y,time0)=y) ∧ (∀ y,(H (y,time1):GH)=x) := by
  let A := Rep x
  obtain ⟨ρ,hρ,hg⟩ := exists_gap A.D
  let r := min ρ ε
  have hr : 0<r := lt_min hρ hε
  have hrε : r≤ε := min_le_right _ _
  have gap : Gap A.D r := by
    intro a b c d h
    linarith [hg a b c d h,min_le_left ρ ε]
  have L : LocalData A r := ⟨Rep_sep x,hr,gap⟩
  refine ⟨r,hr,hrε,?_⟩
  have he : mkGH A=x := mkGH_Rep x
  rw [← he]
  exact ⟨locContract L,locContract_continuous L,locContract_zero L,locContract_one L⟩

end BCZ
