import RayCover
namespace LowerAssouad
open Set
noncomputable section

def rayLowerDim : ℝ := sSup {t : ℝ | rayLowerExp t}
def rayUpperDim : ℝ := sInf {t : ℝ | rayUpperExp t}

theorem ray_lower_le_upper {t u : ℝ} (ht : rayLowerExp t) (hu : rayUpperExp u) : t≤u := by
  obtain ⟨ht0,c,hc,HC⟩ := ht
  obtain ⟨hu0,C,hC,HU⟩ := hu
  obtain ⟨x,hx⟩ := F_nonempty
  let xx : Ray := decode ⟨x,hx⟩
  by_contra htu
  have htu' : u<t := lt_of_not_ge htu
  let a := (5:ℝ)^(t-u)
  have ha : 1<a := by
    dsimp [a]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have H (k : ℕ) : a^(k+1)≤C/c := by
    let R : ℝ := 1/5
    let r := R*scale (k+1)
    have hr : 0<r := by dsimp [r,R]; positivity [scale_pos (k+1)]
    have hrr : r<R := by
      dsimp [r,R]
      have h := scale_lt (show 0<k+1 by omega)
      rw [scale_zero] at h
      linarith
    have hR : R<1 := by norm_num [R]
    obtain ⟨S,hS,hS'⟩ := HU xx r R hr hrr hR
    have HH := (HC xx r R hr hrr hR S hS).trans hS'
    have he : R/r=(5:ℝ)^(k+1) := by
      apply (div_eq_iff (ne_of_gt hr)).mpr
      dsimp [r]
      nlinarith [scale_inverse (k+1)]
    rw [he, pow_rpow_swap, pow_rpow_swap] at HH
    have hp : 0<((5:ℝ)^u)^(k+1) := by positivity
    apply (le_div_iff₀ hc).mpr
    have haeq : a=((5:ℝ)^t)/((5:ℝ)^u) := by
      dsimp [a]
      exact Real.rpow_sub (by norm_num : 0<(5:ℝ)) _ _
    rw [haeq,div_pow]
    calc
      _ = c*((5:ℝ)^t)^(k+1)/((5:ℝ)^u)^(k+1) := by ring
      _ ≤ C := (div_le_iff₀ hp).mpr HH
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/c) ha
  have hk' : a^k≤a^(k+1) := by
    rw [pow_succ]
    nlinarith [pow_nonneg (le_of_lt (zero_lt_one.trans ha)) k]
  exact (not_lt_of_ge ((hk'.trans (H k)))) hk

theorem ray_lower_bdd : BddAbove {t : ℝ | rayLowerExp t} :=
  ⟨sDim, fun _ ht => ray_lower_le_upper ht ray_upper_s⟩

theorem ray_lower_nonempty : {t : ℝ | rayLowerExp t}.Nonempty :=
  ⟨0,ray_all_lower 0 le_rfl sDim_pos⟩

theorem rayLowerDim_eq : rayLowerDim=sDim := by
  apply le_antisymm
  · exact csSup_le ray_lower_nonempty (fun _ ht => ray_lower_le_upper ht ray_upper_s)
  · by_contra h
    have hlt : rayLowerDim<sDim := lt_of_not_ge h
    have h0 : 0≤rayLowerDim := le_csSup ray_lower_bdd (ray_all_lower 0 le_rfl sDim_pos)
    let t := (rayLowerDim+sDim)/2
    have ht0 : 0≤t := by dsimp [t]; linarith [sDim_pos]
    have hts : t<sDim := by dsimp [t]; linarith
    have H := le_csSup ray_lower_bdd (ray_all_lower t ht0 hts)
    change t≤rayLowerDim at H
    dsimp [t] at H
    linarith

theorem rayUpperDim_eq : rayUpperDim=sDim := by
  have hn : {t : ℝ | rayUpperExp t}.Nonempty := ⟨sDim,ray_upper_s⟩
  have hb : BddBelow {t : ℝ | rayUpperExp t} := ⟨0,fun _ ht => ht.1⟩
  apply le_antisymm
  · exact csInf_le hb ray_upper_s
  · apply le_csInf hn
    intro u hu
    by_contra h
    have hlt : u<sDim := lt_of_not_ge h
    let t := (u+sDim)/2
    have ht0 : 0≤t := by dsimp [t]; linarith [hu.1,sDim_pos]
    have hts : t<sDim := by dsimp [t]; linarith
    have H := ray_lower_le_upper (ray_all_lower t ht0 hts) hu
    dsimp [t] at H
    linarith


/-- Every ball of radius R is covered by at most three radius-R/2 balls. -/
theorem ray_doubling (x : Ray) (R : ℝ) (hR : 0<R) :
    ∃ S : Finset Ray, rayCovers x R (R/2) S ∧ S.card≤3 := by
  classical
  by_cases hsmall : R≤1
  · obtain ⟨k,hk,hk'⟩ := depth_below hR hsmall
    have hkr : scale (k+1)≤R/2 := by rw [scale_succ]; linarith
    obtain ⟨S,hS,hN⟩ := ray_cover_upper_at (x:=x) (j:=k+1) (by omega) hk hk' hkr
    refine ⟨S,hS,hN.trans ?_⟩
    simpa using N_upper (walk root (pref x.val k)) 1
  · obtain ⟨S,hS,hN⟩ := ray_cover_upper_at (x:=x) (R:=1) (r:=R/2) (k:=0) (j:=1)
      (by omega) (by rw [scale_zero]) (by rw [scale_zero]; norm_num) (by simp [scale]; linarith)
    refine ⟨S,?_,hN.trans ?_⟩
    · intro y hy
      apply hS y
      simpa [scale_zero,pref] using (dist_le_scale_iff y x 0).mpr (by simp [pref])
    · simpa using N_upper (walk root (pref x.val 0)) 1

/-- The source's sharp annular witness at every 0<R<1. -/
theorem ray_annulus (x : Ray) (R : ℝ) (hR : 0<R) (hR' : R<1) :
    ∃ y : Ray, R/5<dist x y ∧ dist x y≤R := by
  obtain ⟨k,hk,hk'⟩ := depth_below hR hR'.le
  let v := pref x.val k
  have hv := x.property k
  have h0 : valid root (v++[0]) := (valid_append root v _).mpr ⟨hv,by simp [valid,zero_mem]⟩
  have h1 : valid root (v++[1]) := (valid_append root v _).mpr ⟨hv,by simp [valid,one_mem]⟩
  obtain ⟨a,ha⟩ := rayCyl_nonempty h0
  obtain ⟨b,hb⟩ := rayCyl_nonempty h1
  have hpa : pref a.val (k+1)=v++[0] := by
    change pref a.val (v++[0]).length=v++[0] at ha
    simpa [v] using ha
  have hpb : pref b.val (k+1)=v++[1] := by
    change pref b.val (v++[1]).length=v++[1] at hb
    simpa [v] using hb
  have hpa' : pref a.val k=v := by
    have H := congrArg (List.take k) hpa
    rw [prefix_take _ (by omega)] at H
    have hvl : v.length=k := by simp [v]
    simpa [←hvl,List.take_append] using H
  have hpb' : pref b.val k=v := by
    have H := congrArg (List.take k) hpb
    rw [prefix_take _ (by omega)] at H
    have hvl : v.length=k := by simp [v]
    simpa [←hvl,List.take_append] using H
  have hda : dist x a≤scale k := (dist_le_scale_iff _ _ _).mpr hpa'.symm
  have hdb : dist x b≤scale k := (dist_le_scale_iff _ _ _).mpr hpb'.symm
  have hab : scale k≤dist a b := by
    by_contra h
    have H := (dist_lt_scale_iff a b k).mp (lt_of_not_ge h)
    rw [hpa,hpb] at H
    simp at H
  have H := hab.trans (ultra_dist a x b)
  rw [dist_comm a x] at H
  by_cases hh : scale k≤dist x a
  · exact ⟨a,by linarith,hda.trans hk⟩
  · have hh' : scale k≤dist x b := by
      by_contra h
      exact (not_lt_of_ge H (max_lt (lt_of_not_ge hh) (lt_of_not_ge h))).elim
    exact ⟨b,by linarith,hdb.trans hk⟩

theorem ray_no_isolated (x : Ray) (ε : ℝ) (hε : 0<ε) :
    ∃ y : Ray, y≠x ∧ dist x y<ε := by
  let R := min (ε/2) (1/2)
  have hR : 0<R := by dsimp [R]; positivity
  have hR' : R<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨y,hy,hy'⟩ := ray_annulus x R hR hR'
  refine ⟨y,?_,hy'.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  intro h
  rw [h,dist_self] at hy
  linarith

#print axioms rayLowerDim_eq
#print axioms rayUpperDim_eq
#print axioms ray_doubling
#print axioms ray_annulus
#print axioms ray_no_isolated
end
end LowerAssouad
