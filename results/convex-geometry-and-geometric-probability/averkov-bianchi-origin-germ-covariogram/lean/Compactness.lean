import Density
import Area
import Residual
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sequences

open Set Filter Metric MeasureTheory Finset
open scoped RealInnerProductSpace Topology ENNReal
namespace Covariogram
noncomputable section

def centroid {d : ℕ} (K : Body d) : E d :=
  (volumeR (carrier K))⁻¹ • (∫ x in carrier K, x ∂volume)

def kappa (d : ℕ) : ℝ := volumeR (Metric.closedBall (0:E d) 1)

/-- Ordinary centroid, Hausdorff continuity and Blaschke compactness,
and Cauchy's projection derivative.  The compactness premise is
the bounded positive-volume body family, NOT the competitor locus. -/
structure CompactTheory (d : ℕ) where
  center : Body d→Body d
  reflect : Body d→Body d
  center_carrier : ∀ K,carrier (center K)=transSet (carrier K) (-centroid K)
  reflect_carrier : ∀ K,carrier (reflect K)=pointOpp (carrier K)
  centroid_trans : ∀ (K H : Body d) (a : E d),carrier H=transSet (carrier K) a→centroid H=centroid K+a
  centroid_reflect : ∀ (K H : Body d),carrier H=pointOpp (carrier K)→centroid H= -centroid K
  centroid_mem : ∀ K : Body d,centroid K∈carrier K
  centroid_cont : Continuous (@centroid d)
  center_cont : Continuous center
  reflect_cont : Continuous reflect
  vol_pos : ∀ K : Body d,0<volumeR (carrier K)
  vol_cont : Continuous (fun K : Body d=>volumeR (carrier K))
  covar_cont : ∀ x : E d,Continuous (fun K : Body d=>covar K x)
  compact_bounded_pos : ∀ R v : ℝ,0<v→IsCompact
    {K : Body d|(∀ x∈carrier K,‖x‖≤R) ∧ v≤volumeR (carrier K)}
  brightness : Body d→E d→ℝ
  directional : ∀ K u,‖u‖=1→
    HasDerivWithinAt (fun t : ℝ=>covar K (t•u)) (-brightness K u) (Set.Ici 0) 0
  brightness_bound : ∀ K R, (∀ x∈carrier K,‖x‖≤R)→0<R→
    ∀ u,‖u‖=1→brightness K u≤kappa (d-1)*R^(d-1)
  kappa_pos : ∀ j,0<kappa j

/-- The John ellipsoid, in principal-axis coordinates, yields these
elementary volume, orthogonal projection, and containment consequences.
The last bound uses max semi-axis ≤ sum of semi-axes. -/
structure JohnData {d : ℕ} (T : CompactTheory d) (K : Body d) where
  a : Fin d→ℝ
  c : E d
  pos : ∀ i,0<a i
  ell_vol_lower : kappa d*(∏ i,a i)≤volumeR (carrier K)
  ell_vol_upper : volumeR (carrier K)≤(d:ℝ)^d*kappa d*(∏ i,a i)
  ell_projection : ∀ i,∃ u : E d,‖u‖=1 ∧ kappa (d-1)*(∏ j∈univ.erase i,a j)≤T.brightness K u
  ell_radius : ∀ x∈carrier K,‖x-c‖≤(d:ℝ)*(∑ i,a i)

theorem carrier_ext {d : ℕ} {K H : Body d} (h : carrier K=carrier H) : K=H :=
  Subtype.ext (ConvexBody.ext h)

theorem trans_trans {d : ℕ} (S : Set (E d)) (a b : E d) :
    transSet (transSet S a) b=transSet S (a+b) := by
  ext x
  simp only [transSet_mem]
  rw [show x-b-a=x-(a+b) by abel]

theorem trans_zero {d : ℕ} (S : Set (E d)) : transSet S 0=S := by
  ext x; simp [transSet_mem]

theorem pointOpp_trans {d : ℕ} (S : Set (E d)) (a : E d) :
    pointOpp (transSet S a)=transSet (pointOpp S) (-a) := by
  ext x
  simp only [pointOpp,transSet_mem,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y-a,hy,by simp; abel⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y+a,by simpa using hy,by calc
      -(y+a)= -y-a := by abel
      _ = (x- -a)-a := by rw [h]
      _ = x := by abel⟩

theorem covar_trans {d : ℕ} {K H : Body d} (a : E d)
    (h : carrier H=transSet (carrier K) a) (x : E d) :
    covar H x=covar K x := by
  have he : carrier H ∩ transSet (carrier H) x =
    transSet (carrier K ∩ transSet (carrier K) x) a := by
    rw [h]
    ext y
    simp only [mem_inter_iff,transSet_mem]
    rw [show y-x-a=y-a-x by abel]
  unfold covar
  change volumeR (carrier H ∩ transSet (carrier H) x)=volumeR (carrier K ∩ transSet (carrier K) x)
  rw [he,volumeR_trans]

theorem center_zero {d : ℕ} (T : CompactTheory d) (K : Body d) :
    centroid (T.center K)=0 := by
  rw [T.centroid_trans K _ _ (T.center_carrier K),add_neg_cancel]

theorem center_match {d : ℕ} (T : CompactTheory d) {K H : Body d}
    (hH : centroid H=0) :
    Congruent K H ↔ H=T.center K ∨ H=T.reflect (T.center K) := by
  constructor
  · rintro ⟨a,ha|ha⟩
    · left
      apply carrier_ext
      rw [T.center_carrier,ha]
      have h := T.centroid_trans K H a ha
      rw [hH] at h
      rw [show a= -centroid K by calc
        a = (centroid K+a)-centroid K := by abel
        _ = 0-centroid K := by rw [← h]
        _ = -centroid K := by simp]
    · right
      apply carrier_ext
      have hh : carrier H=transSet (carrier (T.reflect K)) a := by rw [T.reflect_carrier]; exact ha
      have h := T.centroid_trans (T.reflect K) H a hh
      rw [T.centroid_reflect K _ (T.reflect_carrier K),hH] at h
      rw [T.reflect_carrier,T.center_carrier,pointOpp_trans,ha]
      rw [show a=centroid K by exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg,add_comm,← h])]
      simp
  · rintro (h|h)
    · exact ⟨-centroid K,Or.inl (h ▸ T.center_carrier K)⟩
    · refine ⟨centroid K,Or.inr ?_⟩
      rw [h,T.reflect_carrier,T.center_carrier,pointOpp_trans,neg_neg]

theorem uncenter_congruent {d : ℕ} (T : CompactTheory d) {K H : Body d}
    (h : Congruent K (T.center H)) : Congruent K H := by
  rcases h with ⟨a,h|h⟩
  · refine ⟨a+centroid H,Or.inl ?_⟩
    rw [T.center_carrier] at h
    rw [← trans_trans,← h,trans_trans,neg_add_cancel,trans_zero]
  · refine ⟨a+centroid H,Or.inr ?_⟩
    rw [T.center_carrier] at h
    rw [← trans_trans,← h,trans_trans,neg_add_cancel,trans_zero]

theorem germ_brightness {d : ℕ} (T : CompactTheory d) {K H : Body d}
    (h : Germ K H) (u : E d) (hu : ‖u‖=1) :
    T.brightness K u=T.brightness H u := by
  exact neg_injective (germ_derivative_unique h u _ _ (T.directional K u hu) (T.directional H u hu))

/-- Explicit numerical control of all semiaxes.  No uniform diameter
hypothesis is assumed for competitors. -/
theorem john_uniform {d : ℕ} (hd : 3≤d) (T : CompactTheory d)
    (john : ∀ K,Nonempty (JohnData T K)) (v V B : ℝ) (hv : 0<v) (hV : 0<V) (hB : 0<B) :
    ∃ R : ℝ,0<R ∧ ∀ K : Body d,centroid K=0→
      v≤volumeR (carrier K)→volumeR (carrier K)≤V→
      (∀ u,‖u‖=1→T.brightness K u≤B)→∀ x∈carrier K,‖x‖≤R := by
  have hk : 0<kappa d := T.kappa_pos d
  have hk' : 0<kappa (d-1) := T.kappa_pos _
  let L := v/((d:ℝ)^d*kappa d)
  have hd' : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hL : 0<L := by unfold L; positivity
  let l := kappa (d-1)*L/B
  have hl : 0<l := by unfold l; positivity
  let U := V/(kappa d*l^(d-1))
  have hU : 0<U := by unfold U; positivity
  let R := 2*(d:ℝ)*(d:ℝ)*U
  have hR : 0<R := by unfold R; positivity
  refine ⟨R,hR,?_⟩
  intro K hcent hvK hVK hBK x hx
  obtain ⟨J⟩ := john K
  let a := J.a
  have hpL : L≤∏ i,a i := (div_le_iff₀ (by positivity : 0<(d:ℝ)^d*kappa d)).2
    (by have h:=hvK.trans J.ell_vol_upper; change v≤(d:ℝ)^d*kappa d*(∏ i,a i) at h; linarith)
  have hpB (i : Fin d) : kappa (d-1)*(∏ j∈univ.erase i,a j)≤B := by
    obtain ⟨u,hu,h⟩ := J.ell_projection i
    exact h.trans (hBK u hu)
  have hal (i : Fin d) : l≤a i := by
    have hprod := prod_erase_mul univ a (mem_univ i)
    have h1 := mul_le_mul_of_nonneg_left hpL (T.kappa_pos (d-1)).le
    rw [← hprod] at h1
    have h2 := mul_le_mul_of_nonneg_right (hpB i) (J.pos i).le
    apply (div_le_iff₀ hB).2
    nlinarith
  have hap (i : Fin d) : l^(d-1)≤∏ j∈univ.erase i,a j := by
    have hp : (∏ j∈univ.erase i,l)≤∏ j∈univ.erase i,a j :=
      prod_le_prod (fun _ _=>hl.le) (fun j _=>hal j)
    simpa using hp
  have haU (i : Fin d) : a i≤U := by
    have h1 := mul_le_mul_of_nonneg_right (hap i) (J.pos i).le
    rw [prod_erase_mul univ a (mem_univ i)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (T.kappa_pos d).le
    have h3 := J.ell_vol_lower.trans hVK
    change kappa d*(∏ i,a i)≤V at h3
    apply (le_div_iff₀ (by positivity : 0<kappa d*l^(d-1))).2
    nlinarith
  have hsum : (∑ i,a i)≤(d:ℝ)*U := by
    simpa using sum_le_sum (s:=univ) (fun i _=>haU i)
  have hrad := J.ell_radius x hx
  have h0 := J.ell_radius (centroid K) (T.centroid_mem K)
  rw [hcent,zero_sub,norm_neg] at h0
  have hh : ‖x‖≤‖x-J.c‖+‖J.c‖ := by
    simpa using norm_add_le (x-J.c) J.c
  have hbound := mul_le_mul_of_nonneg_left hsum hd'.le
  unfold R
  change ‖x-J.c‖≤(d:ℝ)*(∑ i,a i) at hrad
  change ‖J.c‖≤(d:ℝ)*(∑ i,a i) at h0
  nlinarith

theorem bounded_body_near {d : ℕ} {K H : Body d} {R : ℝ}
    (hR : ∀ x∈carrier K,‖x‖≤R) (hKH : dist H K<1) :
    ∀ x∈carrier H,‖x‖≤R+1 := by
  intro x hx
  have hh : hausdorffDist (carrier H) (carrier K)<1 := hKH
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hh ConvexBody.hausdorffEDist_ne_top
  have hnorm := norm_add_le (x-y) y
  rw [sub_add_cancel] at hnorm
  rw [dist_eq_norm] at hxy
  linarith [hR y hy]

def Bad {d : ℕ} (T : CompactTheory d) (k m : ℕ) : Set (Body d) :=
  {K|∃ H : Body d,centroid H=0 ∧
    (∀ x : E d,‖x‖<1/(k+1:ℝ)→covar K x=covar H x) ∧
    1/(m+1:ℝ)≤dist H (T.center K) ∧
    1/(m+1:ℝ)≤dist H (T.reflect (T.center K))}

def Rigid {d : ℕ} (K : Body d) : Prop := ∀ H : Body d,Germ K H→Congruent K H

theorem bad_not_rigid {d : ℕ} (T : CompactTheory d) (k m : ℕ) {K : Body d}
    (hK : K∈Bad T k m) : ¬Rigid K := by
  obtain ⟨H,hcent,hg,h1,h2⟩ := hK
  intro h
  have hε : 0<1/(k+1:ℝ) := by positivity
  have hcon := h H ⟨_,hε,hg⟩
  rcases (center_match T hcent).mp hcon with e|e
  · rw [e,dist_self] at h1
    exact (not_le_of_gt (by positivity : 0<1/(m+1:ℝ))) h1
  · rw [e,dist_self] at h2
    exact (not_le_of_gt (by positivity : 0<1/(m+1:ℝ))) h2

theorem bad_cover {d : ℕ} (T : CompactTheory d) (K : Body d) (hK : ¬Rigid K) :
    ∃ p : ℕ×ℕ,K∈Bad T p.1 p.2 := by
  classical
  unfold Rigid at hK
  push_neg at hK
  obtain ⟨H,⟨ε,hε,hg⟩,hn⟩ := hK
  have hn' : ¬Congruent K (T.center H) := fun h=>hn (uncenter_congruent T h)
  have hcent := center_zero T H
  have hne : T.center H≠T.center K ∧ T.center H≠T.reflect (T.center K) := by
    simpa only [center_match T hcent,not_or] using hn'
  have d1 := dist_pos.mpr hne.1
  have d2 := dist_pos.mpr hne.2
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min d1 d2)
  refine ⟨(k,m),T.center H,hcent,?_,?_,?_⟩
  · intro x hx
    rw [covar_trans (-centroid H) (T.center_carrier H) x]
    exact hg x (hx.trans hk)
  · exact hm.le.trans (min_le_left _ _)
  · exact hm.le.trans (min_le_right _ _)
end
end Covariogram
