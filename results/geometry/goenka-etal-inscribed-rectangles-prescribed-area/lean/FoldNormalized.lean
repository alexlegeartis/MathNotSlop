import Fold
import Triangle
import Mathlib.Analysis.LocallyConvex.Separation
open Set MeasureTheory
namespace PrescribedRectangle
noncomputable section

theorem supporting_coeffs {K : Set Plane} (hK : ConvexBody K) {p : Plane} (hp : p∈frontier K) :
    ∃ a b : ℝ,(a≠0 ∨ b≠0) ∧ ∀ q∈K,0≤a*(q.1-p.1)+b*(q.2-p.2) := by
  obtain ⟨f,hf,hineq⟩ := geometric_hahn_banach_of_nonempty_interior_point hK.2.1 hp.2 hK.2.2
  let a := -(f (1,0))
  let b := -(f (0,1))
  have fe (q : Plane) : f q= -(a*q.1+b*q.2) := by
    have he : q=q.1 • ((1,0):Plane)+q.2 • ((0,1):Plane) := by
      apply Prod.ext <;> simp
    rw [he,map_add,map_smul,map_smul]
    simp [a,b]
    ring
  refine ⟨a,b,?_,?_⟩
  · by_contra! h
    apply hf
    apply ContinuousLinearMap.ext
    intro q
    rw [fe,h.1,h.2]
    simp
  · intro q hq
    have h := hineq q hq
    rw [fe,fe] at h
    linarith

theorem cap_area_positive_y {K : Set Plane} (hK : ConvexBody K)
    (hp : 0<area (topCap K 0)) : ∃ q∈K,0<q.2 := by
  by_contra! h
  have hs : topCap K 0 ⊆ (Iic (0:ℝ) ×ˢ {(0:ℝ)} : Set Plane) ∪ (Ici (0:ℝ) ×ˢ {0}) := by
    intro q hq
    have he : q.2=0 := le_antisymm (h q hq.1) hq.2
    rcases le_total q.1 0 with hl|hr
    · exact Or.inl ⟨hl,he⟩
    · exact Or.inr ⟨hr,he⟩
  have hz : volume ((Set.univ : Set ℝ) ×ˢ ({0}:Set ℝ))=0 := by
    change ((volume : Measure ℝ).prod volume) _=0
    rw [Measure.prod_prod]
    simp
  have hsub : topCap K 0 ⊆ (univ : Set ℝ) ×ˢ ({0}:Set ℝ) := by
    intro q hq
    exact ⟨mem_univ _,le_antisymm (h q hq.1) hq.2⟩
  have hzero := measure_mono_null hsub hz
  simp [area,Measure.real,hzero] at hp

theorem normalized_cap_strip {K : Set Plane} (hK : ConvexBody K)
    {w h : ℝ} (hw : 0<w) (hh : 0<h)
    (h00 : (0,0)∈frontier K) (hw0 : (w,0)∈frontier K)
    (h0h : (0,-h)∈K) (hwh : (w,-h)∈K)
    (hbig : 0<area (topCap K 0)) : ∀ q∈topCap K 0,q.1∈Icc 0 w := by
  obtain ⟨p,hp,hpy⟩ := cap_area_positive_y hK hbig
  have fmem {x : Plane} (hx : x∈frontier K) : x∈K := by
    have h := frontier_subset_closure hx
    rwa [hK.1.isClosed.closure_eq] at h
  obtain ⟨a,b,hn,hside⟩ := supporting_coeffs hK h00
  obtain ⟨c,d,hn',hside'⟩ := supporting_coeffs hK hw0
  intro q hq
  have ha := hside (w,0) (fmem hw0)
  have hb := hside (0,-h) h0h
  have hc := hside p hp
  have hd := hside q hq.1
  have he := hside' (0,0) (fmem h00)
  have hf := hside' (w,-h) hwh
  have hg := hside' p hp
  have hj := hside' q hq.1
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,sub_self,mul_zero,zero_add,add_zero] at ha hb hc hd he hf hg hj
  refine ⟨capSide hw hh hn ha hb hpy hc hq.2 hd,?_⟩
  have hright : 0≤w-q.1 :=
    capSide hw hh (by simpa using hn' : -c≠0 ∨ d≠0) (by linarith only [he])
      hf hpy (show 0≤(-c)*(w-p.1)+d*p.2 by linarith only [hg])
      hq.2 (by linarith only [hj])
  linarith

theorem normalized_fold_exists {K : Set Plane} (hK : ConvexBody K) {w h : ℝ}
    (hw : 0<w) (hh : 0<h) (wh : w*h=4/9)
    (h00 : (0,0)∈frontier K) (hw0 : (w,0)∈frontier K)
    (h0h : (0,-h)∈K) (hwh : (w,-h)∈K)
    (big : 2/9≤area (topCap K 0)) :
    ∃ t : ℝ,2/9≤area (topCap K t) ∧ ∀ q∈topCap K t,(q.1,2*t-q.2)∈K := by
  have hp : 0<area (topCap K 0) := (by norm_num : (0:ℝ)<2/9).trans_le big
  have strip := normalized_cap_strip hK hw hh h00 hw0 h0h hwh hp
  have fmem {x : Plane} (hx : x∈frontier K) : x∈K := by
    have h := frontier_subset_closure hx
    rwa [hK.1.isClosed.closure_eq] at h
  obtain ⟨p,hpK,hmax⟩ := hK.1.exists_isMaxOn (hK.2.2.mono interior_subset) continuous_snd.continuousOn
  let T := p.2
  have height (q : Plane) (hq : q∈K) : q.2≤T := hmax hq
  have capCompact : IsCompact (topCap K 0) := hK.1.inter_right (isClosed_le continuous_const continuous_snd)
  have capConvex : Convex ℝ (topCap K 0) := by
    intro x hx y hy a b ha hb hab
    exact ⟨hK.2.1 hx.1 hy.1 ha hb hab,by change 0≤a*x.2+b*y.2; exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have base : ∀ x∈Icc 0 w,(x,-h)∈K := fun x hx=>(slice_convex hK.2.1 (-h)).ordConnected.out h0h hwh hx
  have tri (hT : h<T) : w*T/2≤area (topCap K 0) := by
    have hTp : 0<T := hh.trans hT
    have hproj : projection (topCap K 0)⊆Icc 0 T := by
      rintro y ⟨q,hq,rfl⟩
      exact ⟨hq.2,height q hq.1⟩
    exact cap_triangle_area capCompact capConvex hp hw hTp ⟨fmem h00,le_rfl⟩
      ⟨fmem hw0,le_rfl⟩ (show (p.1,T)∈topCap K 0 from ⟨hpK,hTp.le⟩) hproj
  exact normalizedFold hK.2.1 hK.1 hw hh wh base strip height big tri

#print axioms normalized_fold_exists
end
end PrescribedRectangle
