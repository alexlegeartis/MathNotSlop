import MarkerFamily
noncomputable section
open Set Function Filter
open scoped Topology
namespace BCZ
theorem combo_continuous {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) (j:ℕ) :
    Continuous (fun p:GH×Cube d×HalfTime=>combo n hn j p.1 p.2.1 p.2.2.val) := by
  let M := fun p:GH×Cube d×HalfTime=>markerGH p.2.1 (n j) (hn j)
  let N := fun p:GH×Cube d×HalfTime=>markerGH p.2.1 (n (j+1)) (hn (j+1))
  have hM : Continuous M := (marker_continuous _ _).comp (continuous_fst.comp continuous_snd)
  have hN : Continuous N := (marker_continuous _ _).comp (continuous_fst.comp continuous_snd)
  have hT : Continuous (fun p:GH×Cube d×HalfTime=>p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let s := fun p:GH×Cube d×HalfTime=>(⟨max 0 (2*p.2.2.val-node j),le_max_left _ _⟩ : {s:ℝ // 0≤s})
  let u := fun p:GH×Cube d×HalfTime=>(⟨max 0 (node j-p.2.2.val),le_max_left _ _⟩ : {s:ℝ // 0≤s})
  have hs : Continuous s := (continuous_const.max ((continuous_const.mul hT).sub continuous_const)).subtype_mk _
  have hu : Continuous u := (continuous_const.max (continuous_const.sub hT)).subtype_mk _
  let A := fun p:GH×Cube d×HalfTime=>ghScale (s p).val (s p).property (M p)
  let B := fun p:GH×Cube d×HalfTime=>ghScale (u p).val (u p).property (N p)
  have HA : Continuous A := ghScale_joint.comp (hM.prodMk hs)
  have HB : Continuous B := ghScale_joint.comp (hN.prodMk hu)
  have HP : Continuous (fun p:GH×Cube d×HalfTime=>p.1) := continuous_fst
  let F := (fun q:GH×GH=>ghProd q.1 q.2) ∘ (fun p:GH×Cube d×HalfTime=>(p.1,A p))
  have HF : Continuous F := ghProd_continuous.comp (HP.prodMk HA)
  let G := fun p:GH×Cube d×HalfTime=>(F p,B p)
  have HG : Continuous G := HF.prodMk HB
  have Hfinal := ghProd_continuous.comp HG
  change Continuous ((fun q:GH×GH=>ghProd q.1 q.2) ∘ G)
  exact Hfinal

-- Restriction to any positive-time open neighbourhood has a locally finite
-- closed cover by dyadic bands (in fact only finitely many can occur there).
theorem paint_continuous {d:ℕ} (n:ℕ→ℕ) (hn:∀ j,0<n j) :
    Continuous (fun p:GH×Cube d×HalfTime=>paint n hn p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let F := fun p:GH×Cube d×HalfTime=>paint n hn p.1 p.2.1 p.2.2
  have hT : Continuous (fun p:GH×Cube d×HalfTime=>p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  by_cases hp : 0<p.2.2.val
  · let V := {q:GH×Cube d×HalfTime|p.2.2.val/2<q.2.2.val}
    have hV : IsOpen V := isOpen_lt continuous_const hT
    have hpV : p∈V := by change p.2.2.val/2<p.2.2.val; linarith
    have hex := exists_band (p.2.2.val/2) (by linarith) (by linarith [p.2.2.property.2])
    obtain ⟨k,hk⟩ := hex
    let B := fun i:Fin (k+2)=>{q:GH×Cube d×HalfTime|node (i.val+1)≤q.2.2.val∧q.2.2.val≤node i.val}
    have hc : ∀ i,IsClosed (B i) := fun i=>(isClosed_le continuous_const hT).inter (isClosed_le hT continuous_const)
    have hcont : ∀ i,ContinuousOn F (B i) := by
      intro i
      apply (combo_continuous n hn i.val).continuousOn.congr
      intro q hq
      exact paint_band n hn q.1 q.2.1 q.2.2 i.val hq
    have H := (locallyFinite_of_finite B).continuousOn_iUnion hc hcont
    have hsub : V⊆⋃ i,B i := by
      intro q hq
      have hq' : 0<q.2.2.val := by change p.2.2.val/2<q.2.2.val at hq; linarith
      let i := band q.2.2 hq'
      have hi : node (i+1)≤q.2.2.val∧q.2.2.val≤node i := band_spec _ _
      have hlt : i<k+2 := by
        by_contra hn
        have hn' : k+1 ≤ i := by omega
        have H := nodes_strict.antitone hn'
        change p.2.2.val/2<q.2.2.val at hq
        linarith [hi.2,hk.1]
      exact mem_iUnion.mpr ⟨⟨i,hlt⟩,hi⟩
    exact (H.mono hsub p hpV).continuousAt (hV.mem_nhds hpV)
  · have hzero : p.2.2.val=0 := by linarith [p.2.2.property.1]
    have he : F p=p.1 := by unfold F paint; rw [dif_neg hp]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/2,by linarith,?_⟩
    intro q hq
    rw [Prod.dist_eq,Prod.dist_eq] at hq
    have h1 : dist q.1 p.1<ε/2 := (le_max_left _ _).trans_lt hq
    have h2 : |q.2.2.val-p.2.2.val|<ε/2 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hq
    rw [hzero,sub_zero,abs_of_nonneg q.2.2.property.1] at h2
    have H := dist_triangle (F q) q.1 p.1
    have H' := paint_close n hn q.1 q.2.1 q.2.2
    change dist (F q) (F p)<ε
    rw [he]
    change dist (F q) q.1≤_ at H'
    linarith

end BCZ
