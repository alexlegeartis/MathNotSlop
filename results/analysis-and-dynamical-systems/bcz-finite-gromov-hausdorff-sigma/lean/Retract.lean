import Recognition
noncomputable section
open Set Function Filter Metric Topology
open scoped Topology
namespace BCZ

theorem scale_oneGH (s:ℝ) (hs:0≤s) : ghScale s hs oneGH=oneGH := by
  unfold oneGH
  rw [ghScale_mk]
  apply (mkGH_eq_iff _ _).mpr
  refine ⟨Corr.graph id surjective_id,?_⟩
  apply le_antisymm _ (Corr.dis_nonneg _ _ _)
  apply Corr.dis_graph_le
  intro i j
  change |s*0-0|≤0
  simp

theorem scale_to_point (s:ℝ) (hs:0≤s) (x:GH) :
    dist (ghScale s hs x) oneGH≤s*dist x oneGH := by
  have H := ghScale_bound s hs x oneGH
  rwa [scale_oneGH] at H

-- Explicit AR transfer, avoiding an extra unformalized ANR-to-AR step.
-- The scaling coefficient is normalized by the distance to the point
-- space so that the retraction remains continuous at every boundary
-- point, even when the neighbourhood retraction has unbounded image.
theorem GH_AR_of_ANR (hANR:MetricANR GH) : MetricAR GH := by
  classical
  intro Y _ e he hB
  let B := range e
  have hBn : B.Nonempty := ⟨e oneGH,⟨oneGH,rfl⟩⟩
  obtain ⟨U,hU,hBU,r,hr,hrid⟩ := hANR Y e he hB
  by_cases hn : Uᶜ.Nonempty
  · let a := fun y:Y=>infDist y B
    let b := fun y:Y=>infDist y Uᶜ
    have ha : Continuous a := continuous_infDist_pt B
    have hb : Continuous b := continuous_infDist_pt Uᶜ
    have hap (y:Y) : 0≤a y := infDist_nonneg
    have hbp (y:Y) : 0≤b y := infDist_nonneg
    have hden (y:Y) : 0<b y+a y := by
      by_cases hy:y∈U
      · have hb' : 0<b y := (hU.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hy)
        linarith [hap y]
      · have ha' : 0<a y := (hB.notMem_iff_infDist_pos hBn).mp (fun h=>hy (hBU h))
        linarith [hbp y]
    let w := fun y:Y=>b y/(b y+a y)
    have hw : Continuous w := hb.div (hb.add ha) (fun y=>(hden y).ne')
    have hwp (y:Y) : 0≤w y := div_nonneg (hbp y) (hden y).le
    have hwu (y:Y) : w y≤1 := (div_le_iff₀ (hden y)).mpr (by linarith [hap y])
    have hw0 (y:Y) (hy:y∉U) : w y=0 := by
      have hh : b y=0 := infDist_zero_of_mem (show y∈Uᶜ from hy)
      unfold w; rw [hh,zero_div]
    have hw1 (y:Y) (hy:y∈B) : w y=1 := by
      have hh : a y=0 := infDist_zero_of_mem hy
      have hbb : 0<b y := (hU.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hBU hy)
      unfold w; rw [hh,add_zero,div_self hbb.ne']
    let D := fun z:U=>dist (r z) oneGH
    have hD : Continuous D := hr.dist continuous_const
    have hDp (z:U) : 0≤D z := dist_nonneg
    let v := fun z:U=>w z.val
    have hv : Continuous v := hw.comp continuous_subtype_val
    let den := fun z:U=>1+(1-v z)*D z
    have hdp (z:U) : 0<den z := by
      have H := mul_nonneg (sub_nonneg.mpr (hwu z.val)) (hDp z)
      change 0<1+(1-v z)*D z
      change 0≤(1-v z)*D z at H
      linarith
    have hdenC : Continuous den := continuous_const.add ((continuous_const.sub hv).mul hD)
    let s := fun z:U=>v z/den z
    have hsp (z:U) : 0≤s z := div_nonneg (hwp z.val) (hdp z).le
    have hs : Continuous s := hv.div hdenC (fun z=>(hdp z).ne')
    let S := fun z:U=>(⟨s z,hsp z⟩:{x:ℝ//0≤x})
    have hS : Continuous S := hs.subtype_mk _
    let F := fun z:U=>ghScale (s z) (hsp z) (r z)
    have hF : Continuous F := ghScale_joint.comp (hr.prodMk hS)
    let g := fun y:Y=>if hy:y∈U then F ⟨y,hy⟩ else oneGH
    have hgon : ContinuousOn g U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have H : Set.domRestrict U g=F := by
        funext z
        change (if hy:z.val∈U then F ⟨z.val,hy⟩ else oneGH)=F z
        rw [dif_pos z.property]
      rw [H]; exact hF
    have hg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro y
      by_cases hy:y∈U
      · exact (hgon y hy).continuousAt (hU.mem_nhds hy)
      · have hgy : g y=oneGH := dif_neg hy
        apply Metric.continuousAt_iff.mpr
        intro ε hε
        let δ := min (1/2:ℝ) (ε/2)
        have hδ : 0<δ := lt_min (by norm_num) (by linarith)
        obtain ⟨η,hη,hη'⟩ := Metric.continuousAt_iff.mp hw.continuousAt δ hδ
        refine ⟨η,hη,?_⟩
        intro z hz
        have hsmall := hη' hz
        rw [Real.dist_eq,hw0 y hy,sub_zero,abs_of_nonneg (hwp z)] at hsmall
        rw [hgy]
        by_cases hzU:z∈U
        · let z' : U := ⟨z,hzU⟩
          have hgz : g z=F z' := dif_pos hzU
          rw [hgz]
          have H := scale_to_point (s z') (hsp z') (r z')
          change dist (F z') oneGH≤s z'*D z' at H
          have hsmall' : v z'<δ := hsmall
          have hh : v z'≤1/2 := (hsmall'.trans_le (min_le_left _ _)).le
          have hdineq : D z'≤2*den z' := by
            have H' := mul_le_mul_of_nonneg_right (show 1≤2*(1-v z') by linarith) (hDp z')
            change D z'≤2*(1+(1-v z')*D z')
            linarith
          have Hratio : D z'/den z'≤2 := (div_le_iff₀ (hdp z')).mpr hdineq
          have Hmul := mul_le_mul_of_nonneg_left Hratio (hwp z)
          change v z'*(D z'/den z')≤v z'*2 at Hmul
          have heq : s z'*D z'=v z'*(D z'/den z') := by unfold s; ring
          rw [heq] at H
          have : 2*v z'<ε := by linarith [hsmall'.trans_le (min_le_right _ _)]
          linarith
        · have hgz : g z=oneGH := dif_neg hzU
          rw [hgz,dist_self]; exact hε
    refine ⟨g,hg,?_⟩
    intro x
    have hx : e x∈U := hBU ⟨x,rfl⟩
    let z:U := ⟨e x,hx⟩
    have hww : v z=1 := hw1 (e x) ⟨x,rfl⟩
    have hss : s z=1 := by
      unfold s den
      rw [hww,sub_self,zero_mul,add_zero,div_one]
    have hgz : g (e x)=F z := dif_pos hx
    rw [hgz]
    change ghScale (s z) (hsp z) (r z)=x
    have hz : r z=x := hrid x
    rw [hz]
    -- Rewrite both the coefficient and its dependent nonnegativity proof.
    have h1 : (⟨s z,hsp z⟩:{x:ℝ//0≤x})=⟨1,by norm_num⟩ := Subtype.ext hss
    exact (congrArg (fun q:{x:ℝ//0≤x}=>ghScale q.val q.property x) h1).trans (ghScale_one x)
  · have hUall : U=univ := by
      ext y
      simp only [mem_univ,iff_true]
      by_contra hy
      exact hn ⟨y,hy⟩
    let g := fun y:Y=>r ⟨y,by rw [hUall]; exact mem_univ _⟩
    have hg : Continuous g := hr.comp (continuous_id.subtype_mk _)
    exact ⟨g,hg,hrid⟩

end BCZ
