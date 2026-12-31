import Recover
import Relative
import Strata
noncomputable section
open Set Function Filter
open scoped Topology
namespace BCZ

theorem paint_param_inject {d:ℕ} (C:Set GH) (n:ℕ→ℕ) (hnlarge:∀ j,d+2≤n j)
    (hn:∀ j,0<n j)
    (hpack:∀ j,∀ x∈C,∀ f:Fin (n j)→Fin (Rep x).n, ¬Packing (Rep x).D (node j/4) f)
    (X Y:GH) (hY:Y∈C) (a b:Cube d) (t u:HalfTime) (ht:0<t.val)
    (he:paint n hn X a t=paint n hn Y b u) : a=b := by
  by_cases hu : 0<u.val
  · let i := band t ht
    let j := band u hu
    have hi : node (i+1)≤t.val ∧ t.val≤node i := band_spec _ _
    have hj : node (j+1)≤u.val ∧ u.val≤node j := band_spec _ _
    rw [paint_band n hn X a t i hi,paint_band n hn Y b u j hj,combo_realization,combo_realization] at he
    let A := Rep X
    let B := firstFactor a n hn i t.val
    let F := secondFactor a n hn i t.val
    let A' := Rep Y
    let B' := firstFactor b n hn j u.val
    let F' := secondFactor b n hn j u.val
    have hA := Rep_sep X
    have hB : B.D.Separating := active_sep _ _ _ _ _
    have hF : F.D.Separating := active_sep _ _ _ _ _
    have hA' := Rep_sep Y
    have hB' : B'.D.Separating := active_sep _ _ _ _ _
    have hF' : F'.D.Separating := active_sep _ _ _ _ _
    have he' : fromFinite (PD3 A.D B.D F.D)=fromFinite (PD3 A'.D B'.D F'.D) := he
    obtain ⟨e,he⟩ := fromFinite_isometry _ _ (PD.sumProd_sep (PD.sumProd_sep hA hB) hF)
      (PD.sumProd_sep (PD.sumProd_sep hA' hB') hF') he'
    let s := max 0 (2*t.val-node i)
    let v := max 0 (node i-t.val)
    let s' := max 0 (2*u.val-node j)
    let v' := max 0 (node j-u.val)
    rcases significant_scale hi with H|H
    · have hp : 0<s := (show 0<node i/2 by linarith [node_pos i]).trans_le H
      obtain ⟨f,hf,hmax⟩ := source_middle a (n i) (hnlarge i) s hp A F hA hF
      have hf' : ∀ p q,(PD3 A.D B.D F.D).d (f p) (f q)=s*markLen a p q := hf
      have hm' : MaxClique (PD3 A.D B.D F.D) (range f) := hmax
      obtain ⟨hh,hhmax⟩ := marker_image a _ _ e he f hf' hm'
      exact recover_marker a b (hnlarge i) (hnlarge j) (hnlarge (j+1)) s s' v' hp
        (le_max_left _ _) (le_max_left _ _) (node i/4) (by linarith [node_pos i])
        (by change node i/2≤s at H; linarith [node_pos i]) Y (hpack i Y hY) _ hh hhmax
    · have hp : 0<v := (show 0<node (i+1)/2 by linarith [node_pos (i+1)]).trans_le H
      obtain ⟨f,hf,hmax⟩ := source_right a (n (i+1)) (hnlarge (i+1)) v hp A B hA hB
      have hf' : ∀ p q,(PD3 A.D B.D F.D).d (f p) (f q)=v*markLen a p q := hf
      have hm' : MaxClique (PD3 A.D B.D F.D) (range f) := hmax
      obtain ⟨hh,hhmax⟩ := marker_image a _ _ e he f hf' hm'
      exact recover_marker a b (hnlarge (i+1)) (hnlarge j) (hnlarge (j+1)) v s' v' hp
        (le_max_left _ _) (le_max_left _ _) (node (i+1)/4) (by linarith [node_pos (i+1)])
        (by change node (i+1)/2≤v at H; linarith [node_pos (i+1)]) Y (hpack (i+1) Y hY) _ hh hhmax
  · exfalso
    obtain ⟨j,hj,f,hf⟩ := significant_packing n hn X a t ht
    have hEq : paint n hn Y b u=Y := by unfold paint; rw [dif_neg hu]
    have H : dist (paint n hn X a t) Y≤0 := by rw [he,hEq,dist_self]
    obtain ⟨g,hg⟩ := near_packing _ _ H f hf
    exact hpack j Y hY g (fun i k hn=>by linarith [hg i k hn,node_pos j])

-- Covers are quantified as indexed open families. This is equivalent to
-- quantifying open covers as sets of opens, by taking the index subtype.
def StrongZSet (C:Set GH) : Prop :=
  ∀ (I:Type) (U:I→Set GH), (∀ i,IsOpen (U i))→(∀ x,∃ i,x∈U i)→
    ∃ g:GH→GH,Continuous g∧CloseForCover U id g∧Disjoint (closure (range g)) C

theorem compact_strongZ (C:Set GH) (hC:IsCompact C) : StrongZSet C :=
  fun _ U ho hc=>strongZ C hC U ho hc

-- Relative universality: the map agrees on the given closed subset,
-- is cover-close to the input, is a genuine embedding on compact K,
-- and has strong Z image.
theorem relative_universality {K:Type} [MetricSpace K] [CompactSpace K]
    (hK:FinDimCompact K) (B:Set K) (hB:IsClosed B)
    (f:K→GH) (hf:Continuous f) (hinj:InjOn f B)
    {I:Type} (U:I→Set GH) (ho:∀ i,IsOpen (U i)) (hc:∀ x,∃ i,x∈U i) :
    ∃ g:K→GH, Continuous g ∧ Injective g ∧ EqOn g f B ∧
      CloseForCover U f g ∧ StrongZSet (range g) := by
  obtain ⟨d,a,ha,ha'⟩ := hK
  let C := range f
  have hC : IsCompact C := isCompact_range hf
  obtain ⟨n,hnmono,hnlarge,hpack⟩ := choose_sizes d C hC
  have hn : ∀ j,0<n j := fun j=>by specialize hnlarge j; omega
  obtain ⟨u,hu,huspec⟩ := Allowance.exists_time U ho hc
  obtain ⟨t,ht,htspec⟩ := relative_time hB (hu.comp hf) (fun x=>(huspec (f x)).1)
  let T := fun x:K=>(⟨t x,(htspec x).1,(htspec x).2.1.trans (huspec (f x)).2.1⟩ : HalfTime)
  have hT : Continuous T := ht.subtype_mk _
  let g := fun x:K=>paint n hn (f x) (a x) (T x)
  have hg : Continuous g := (paint_continuous n hn).comp (hf.prodMk (ha.prodMk hT))
  have gB : EqOn g f B := by
    intro x hx
    unfold g paint
    rw [dif_neg]
    change ¬0<t x
    rw [(htspec x).2.2.mpr hx]
    norm_num
  have ghclose (x:K) : dist (g x) (f x)≤3*t x/4 := paint_close n hn (f x) (a x) (T x)
  refine ⟨g,hg,?_,gB,?_,compact_strongZ _ (isCompact_range hg)⟩
  · intro x y he
    by_cases hx:x∈B
    · by_cases hy:y∈B
      · exact hinj hx hy (by rwa [gB hx,gB hy] at he)
      · have ht' : 0<t y := lt_of_le_of_ne (htspec y).1 (fun h=>hy ((htspec y).2.2.mp h.symm))
        apply ha'
        exact (paint_param_inject C n hnlarge hn hpack (f y) (f x) ⟨x,rfl⟩ (a y) (a x) (T y) (T x) ht' he.symm).symm
    · have ht' : 0<t x := lt_of_le_of_ne (htspec x).1 (fun h=>hx ((htspec x).2.2.mp h.symm))
      apply ha'
      exact paint_param_inject C n hnlarge hn hpack (f x) (f y) ⟨y,rfl⟩ (a x) (a y) (T x) (T y) ht' he
  · intro x
    obtain ⟨i,hi⟩ := (huspec (f x)).2.2
    have HH := (htspec x).2.1
    change t x≤u (f x) at HH
    exact ⟨i,hi (Metric.mem_ball_self (by linarith [(huspec (f x)).1])),
      hi (Metric.mem_ball.mpr (by linarith [ghclose x,HH,(huspec (f x)).1]))⟩

end BCZ
