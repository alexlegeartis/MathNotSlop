import LineGeometry
import Area
import Lift
import Half

-- Clip
namespace GreedyCut
open Set MeasureTheory
noncomputable section
local instance : Measure.IsAddHaarMeasure (volume : Measure Pt) := Measure.prod.instIsAddHaarMeasure _ _
variable {n : ℕ} {v : Fin n → Pt} {i j : Fin n} {s t : ℝ}
lemma compact_region : IsCompact (region v) :=
  (Set.finite_range v).isCompact_convexHull ℝ
lemma compact_arc : IsCompact (arcHull v i j s t) := by
  apply Set.Finite.isCompact_convexHull
  exact ((Set.toFinite (Ioc i j)).image v).insert _ |>.insert _
lemma compact_other : IsCompact (otherHull v i j s t) := by
  apply Set.Finite.isCompact_convexHull
  exact ((Set.toFinite (Ioc i j)ᶜ).image v).insert _ |>.insert _
lemma different_ends (h : cyclicCCW v) (ij : i<j) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (a : 0<areaR (arcHull v i j s t)) (b : 0<areaR (otherHull v i j s t)) :
    edge v i s≠edge v j t := by
  intro he
  rcases edge_coincidence h ij hs ht he with ⟨e,rfl,rfl⟩|⟨ei,ej,rfl,rfl⟩
  · have ni := nxt i
    have H : Ioc i j = {j} := by
      ext k
      simp only [mem_Ioc,mem_singleton_iff]
      omega
    unfold arcHull at a
    rw [H,edge_one,edge_zero,←e] at a
    simp [convexHull_singleton,areaR] at a
  · have e : next j=i := by have H := nxt j; apply Fin.ext; omega
    have H : (Ioc i j)ᶜ = {i} := by
      ext k
      simp only [mem_compl_iff,mem_Ioc,mem_singleton_iff]
      omega
    unfold otherHull at b
    rw [H,edge_zero,edge_one,e] at b
    simp [convexHull_singleton,areaR] at b
lemma clipping_from_signs (h : cyclicCCW v) (ij : i<j) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (hne : edge v i s≠edge v j t)
    (p : Pt) (hp : p∈region v) (hn : side (edge v i s) (edge v j t) p<0)
    (q : Pt) (hq : q∈region v) (hpos : 0<side (edge v i s) (edge v j t) q) :
    let x := edge v i s; let y := edge v j t
    let A := arcHull v i j s t; let B := otherHull v i j s t
    A∪B=region v ∧ A∩B=segment ℝ x y ∧
      A=region v∩{z|side x y z≤0} ∧ B=region v∩{z|0≤side x y z} := by
  dsimp only
  let x := edge v i s
  let y := edge v j t
  let A := arcHull v i j s t
  let B := otherHull v i j s t
  have E := arc_endpoints (v:=v) i j s t
  have G := line_section h hs ht hne p hp hn q hq hpos
  have ⟨ha,hb⟩ := arc_sides h ij hs ht
  have ⟨hAr,hBr⟩ := arc_region (v:=v) hs ht (i:=i) (j:=j)
  have hAn : A.Nonempty := ⟨x,(E (left_mem_segment ℝ x y)).1⟩
  have hBn : B.Nonempty := ⟨x,(E (left_mem_segment ℝ x y)).2⟩
  have hU : A∪B=region v := clips_of_line (convex_convexHull _ _) (convex_convexHull _ _) hAn hBn
    (region_join i j s t hs ht) ha hb (fun z hz h0=>E (G z hz h0))
  have hI : A∩B=segment ℝ x y := by
    refine subset_antisymm ?_ E
    rintro z ⟨za,zb⟩
    exact G z (hAr za) (le_antisymm (ha z za) (hb z zb))
  have hA : A = region v∩{z|side x y z≤0} := by
    refine subset_antisymm (fun z hz=>⟨hAr hz,ha z hz⟩) ?_
    rintro z ⟨hz,h0⟩
    rw [←hU] at hz
    rcases hz with hz|hz
    · exact hz
    · exact (E (G z (hBr hz) (le_antisymm h0 (hb z hz)))).1
  have hB : B = region v∩{z|0≤side x y z} := by
    refine subset_antisymm (fun z hz=>⟨hBr hz,hb z hz⟩) ?_
    rintro z ⟨hz,h0⟩
    rw [←hU] at hz
    rcases hz with hz|hz
    · exact (E (G z (hAr hz) (le_antisymm (ha z hz) h0))).2
    · exact hz
  exact ⟨hU,hI,hA,hB⟩
lemma actual_clip (h : cyclicCCW v) (ij : i<j) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (a : 0<areaR (arcHull v i j s t)) (b : 0<areaR (otherHull v i j s t)) :
    SplitR (region v) (arcHull v i j s t) (otherHull v i j s t) (edge v i s) (edge v j t) := by
  have ha := body_pos compact_arc (convex_convexHull ℝ _) a
  have hb := body_pos compact_other (convex_convexHull ℝ _) b
  have hn := different_ends h ij hs ht a b
  have ⟨A,B⟩:=arc_sides h ij hs ht
  have ⟨⟨p,hp,hpn⟩,⟨q,hq,hqp⟩⟩:=strict_side hn ha hb A B
  have ⟨hAr,hBr⟩:=arc_region (v:=v) hs ht (i:=i) (j:=j)
  have ⟨u,i',e,f⟩:=clipping_from_signs h ij hs ht hn p (hAr hp) hpn q (hBr hq) hqp
  have hc : bodyR (region v) := ⟨compact_region,convex_convexHull ℝ _,ha.2.2.mono (interior_mono hAr)⟩
  have d : Disjoint (interior (arcHull v i j s t)) (interior (otherHull v i j s t)) := by
    apply Set.disjoint_left.mpr
    intro z za zb
    have E := le_antisymm (A z (interior_subset za)) (B z (interior_subset zb))
    obtain ⟨p,hp,hp'⟩ := (side_perturb hn za E).2
    exact not_lt_of_ge (A p hp) hp'
  exact ⟨hc,ha,hb,u,i',d,derive_area ha hb d u,
    derive_per ha hb d u i' (frontier_ends h hc hn (edge_in_region i hs) (edge_in_region j ht)
      p (hAr hp) hpn q (hBr hq) hqp) (fin_bd v (fun z hz=>boundary_coverage h hc hz))⟩
end
end GreedyCut

-- Endpoints
open Set Filter
open scoped Topology
namespace GreedyCut
variable {K A B : Set Pt} {x y : Pt}
lemma seam_interior (a : bodyR A) (b : bodyR B) (k : Convex ℝ K)
    (cover : A ∪ B = K) (seam : A ∩ B = segment ℝ x y) :
    (interior K ∩ segment ℝ x y).Nonempty := by
  obtain ⟨p,hp⟩ := a.2.2
  obtain ⟨q,hq⟩ := b.2.2
  rw [← seam]
  apply isPreconnected_closed_iff.mp k.interior.isPreconnected A B a.1.isClosed b.1.isClosed
  · rw [cover]; exact interior_subset
  · exact ⟨p,interior_mono (show A ⊆ K by rw [← cover]; exact subset_union_left) hp,interior_subset hp⟩
  · exact ⟨q,interior_mono (show B ⊆ K by rw [← cover]; exact subset_union_right) hq,interior_subset hq⟩
lemma push_line {f : Pt →L[ℝ] ℝ} {u : ℝ} {d : Pt} (hd : f d = 0)
    (hx : x ∈ interior K) (e : f x = u) :
    ∃ t : ℝ, 0<t ∧ x+t • d ∈ K ∩ {z | f z = u} := by
  have c : Continuous (fun t : ℝ => x+t • d) := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • d ∈ K := by
    have r : Tendsto (fun t : ℝ => x+t • d) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      simpa using (c.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0) |>.tendsto
    exact r.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,ht'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t,ht',ht,by simp [e,hd]⟩
lemma ker_dir (f : Pt →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ d : Pt, d≠0 ∧ f d=0 := by
  let p : Pt := (1,0)
  let q : Pt := (0,1)
  refine ⟨f q • p - f p • q,?_,by simp [mul_comm]⟩
  intro h
  have hp := congrArg Prod.snd h
  have hq := congrArg Prod.fst h
  simp [p,q] at hp hq
  apply hf
  apply ContinuousLinearMap.ext
  intro z
  have e : z = z.1 • p + z.2 • q := by ext <;> simp [p,q]
  calc
    f z = f (z.1 • p + z.2 • q) := congrArg f e
    _ = 0 := by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      change z.1*f (1,0)+z.2*f (0,1)=0
      rw [hp,hq,mul_zero,mul_zero,add_zero]
lemma endpoint_frontier (f : Pt →L[ℝ] ℝ) (u : ℝ) (hn : x ≠ y)
    (se : segment ℝ x y = K ∩ {z | f z=u}) : x ∈ frontier K := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  rw [se] at hx hy
  refine ⟨subset_closure hx.1,fun hi => ?_⟩
  have h0 : f (x-y) = 0 := by rw [map_sub,show f x=u from hx.2,show f y=u from hy.2,sub_self]
  obtain ⟨t,ht,hz⟩ := push_line h0 hi (show f x=u from hx.2)
  rw [← se] at hz
  obtain ⟨a,b,ha,hb,h,e⟩ := hz
  have eq : (b+t) • (x-y) = 0 := by
    calc
      _ = (x+t • (x-y)) - (a • x + b • y) := by rw [show a=1-b by linarith]; module
      _ = 0 := by rw [e,sub_self]
  exact (smul_ne_zero (by linarith : b+t ≠ 0) (sub_ne_zero.mpr hn)) eq
end GreedyCut
namespace GreedyCut
lemma seam_ne {K : Set Pt} {x y : Pt} (f : Pt →L[ℝ] ℝ) (hf : f ≠ 0) (u : ℝ)
    (se : segment ℝ x y = K ∩ {z | f z=u}) (hp : (interior K ∩ segment ℝ x y).Nonempty) : x≠y := by
  intro h
  subst y
  rw [segment_same] at se hp
  obtain ⟨z,hz,hx⟩ := hp
  have eq : z = x := hx
  subst z
  obtain ⟨d,hd,he⟩ := ker_dir f hf
  have r : x ∈ K ∩ {z | f z=u} := by rw [← se]; exact mem_singleton _
  obtain ⟨t,ht,h⟩ := push_line he hz (show f x=u from r.2)
  rw [← se,mem_singleton_iff] at h
  exact (smul_ne_zero ht.ne' hd) (add_left_cancel (h.trans (add_zero x).symm))
end GreedyCut

-- Polygon
namespace GreedyCut
open Set
noncomputable section
variable {n : ℕ} {v : Fin n → Pt} {A B : Set Pt} {x y : Pt}
/-- Bare geometric notion; no area or perimeter formula is assumed. -/
structure RawSplit (K A B : Set Pt) (x y : Pt) : Prop where
  parent : bodyR K
  left : bodyR A
  right : bodyR B
  cover : A ∪ B = K
  seam : A ∩ B = segment ℝ x y
  apart : Disjoint (interior A) (interior B)
lemma SplitR.raw {K A B : Set Pt} {x y : Pt} (h : SplitR K A B x y) : RawSplit K A B x y :=
  ⟨h.parent,h.left,h.right,h.cover,h.seam,h.apart⟩
lemma raw_split_line (h : RawSplit (region v) A B x y) :
    x≠y ∧ x∈frontier (region v) ∧ y∈frontier (region v) ∧
    ((A=region v∩{z|side x y z≤0} ∧ B=region v∩{z|0≤side x y z}) ∨
     (B=region v∩{z|side x y z≤0} ∧ A=region v∩{z|0≤side x y z})) := by
  obtain ⟨f,u,hf,ha,hb⟩:=half_clips h.left h.right h.parent.2.1 h.cover h.apart
  have E : segment ℝ x y = region v∩{z|f z=u} := by
    rw [←h.seam,ha,hb]
    ext z
    constructor
    · rintro ⟨⟨hz,h1⟩,⟨_,h2⟩⟩
      exact ⟨hz,le_antisymm h1 h2⟩
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,he.le⟩,⟨hz,he.ge⟩⟩
  have hn := seam_ne f hf u E (seam_interior h.left h.right h.parent.2.1 h.cover h.seam)
  have ex : f x=u := by
    have H := left_mem_segment ℝ x y
    rw [E] at H
    exact H.2
  have ey : f y=u := by
    have H := right_mem_segment ℝ x y
    rw [E] at H
    exact H.2
  obtain ⟨c,hc,F⟩:=functional_line f (ex.trans ey.symm) hn hf
  have C : ∀ z, f z-u=c*side x y z := by intro z; simpa [ex] using F z
  refine ⟨hn,endpoint_frontier f u hn E,endpoint_frontier f u hn.symm (by rw [segment_symm];exact E),?_⟩
  rcases lt_or_gt_of_ne hc with hc|hc
  · right
    constructor
    · rw [hb]
      ext z
      simp only [mem_inter_iff,mem_setOf_eq]
      constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by have H := C z; by_contra! h; linarith [mul_neg_of_neg_of_pos hc h]⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by linarith [C z,mul_nonneg_of_nonpos_of_nonpos hc.le hz']⟩
    · rw [ha]
      ext z
      simp only [mem_inter_iff,mem_setOf_eq]
      constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by have H := C z; by_contra! h; linarith [mul_pos_of_neg_of_neg hc h]⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by linarith [C z,mul_nonpos_of_nonpos_of_nonneg hc.le hz']⟩
  · left
    constructor
    · rw [ha]
      ext z
      simp only [mem_inter_iff,mem_setOf_eq]
      constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by have H := C z; by_contra! h; linarith [mul_pos hc h]⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by linarith [C z,mul_nonpos_of_nonneg_of_nonpos hc.le hz']⟩
    · rw [hb]
      ext z
      simp only [mem_inter_iff,mem_setOf_eq]
      constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by have H := C z; by_contra! h; linarith [mul_neg_of_pos_of_neg hc h]⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨hz,by linarith [C z,mul_nonneg hc.le hz']⟩
lemma raw_split_signs (h : RawSplit (region v) A B x y) :
    (∃ p∈region v,side x y p<0) ∧ (∃ q∈region v,0<side x y q) := by
  obtain ⟨hn,_,_,e⟩:=raw_split_line h
  rcases e with ⟨ha,hb⟩|⟨hb,ha⟩
  · obtain ⟨⟨p,hp,hpn⟩,⟨q,hq,hqpos⟩⟩ := strict_side hn h.left h.right
      (fun z hz=> (show z∈region v∩{z|side x y z≤0} by rwa [←ha]).2)
      (fun z hz=> (show z∈region v∩{z|0≤side x y z} by rwa [←hb]).2)
    exact ⟨⟨p,(show p∈region v∩{z|side x y z≤0} by rwa [←ha]).1,hpn⟩,⟨q,(show q∈region v∩{z|0≤side x y z} by rwa [←hb]).1,hqpos⟩⟩
  · obtain ⟨⟨p,hp,hpn⟩,⟨q,hq,hqpos⟩⟩ := strict_side hn h.right h.left
      (fun z hz=> (show z∈region v∩{z|side x y z≤0} by rwa [←hb]).2)
      (fun z hz=> (show z∈region v∩{z|0≤side x y z} by rwa [←ha]).2)
    exact ⟨⟨p,(show p∈region v∩{z|side x y z≤0} by rwa [←hb]).1,hpn⟩,⟨q,(show q∈region v∩{z|0≤side x y z} by rwa [←ha]).1,hqpos⟩⟩
/-- Every bare convex split of an actual strict polygon satisfies the
area and perimeter identities; the SplitR fields do not restrict admissibility. -/
lemma raw_to_split (hc : cyclicCCW v) (h : RawSplit (region v) A B x y) :
    SplitR (region v) A B x y := by
  obtain ⟨hne,_,_,_⟩:=raw_split_line h
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩:=raw_split_signs h
  have hx : x∈region v := by
    have H := left_mem_segment ℝ x y
    rw [←h.seam] at H
    rw [←h.cover]; exact Or.inl H.1
  have hy : y∈region v := by
    have H := right_mem_segment ℝ x y
    rw [←h.seam] at H
    rw [←h.cover]; exact Or.inl H.1
  exact ⟨h.parent,h.left,h.right,h.cover,h.seam,h.apart,
    derive_area h.left h.right h.apart h.cover,
    derive_per h.left h.right h.apart h.cover h.seam
      (frontier_ends hc h.parent hne hx hy p hp hp' q hq hq')
      (fin_bd v (fun z hz=>boundary_coverage hc h.parent hz))⟩
lemma raw_iff_split (hc : cyclicCCW v) : RawSplit (region v) A B x y ↔ SplitR (region v) A B x y :=
  ⟨raw_to_split hc,SplitR.raw⟩
lemma actual_chord (hc : cyclicCCW v) (h : SplitR (region v) A B x y) :
    x ∈ frontier (region v) ∧ y ∈ frontier (region v) ∧
    ∀ i s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → x = edge v i s → y ≠ edge v i t := by
  obtain ⟨hne,hx,hy,_⟩:=raw_split_line h.raw
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩:=raw_split_signs h.raw
  refine ⟨hx,hy,?_⟩
  intro i s t hs ht e e'
  have ex : side (v i) (v (next i)) x=0 := by rw [e]; exact edge_side_zero i s
  have ey : side (v i) (v (next i)) y=0 := by rw [e']; exact edge_side_zero i t
  exact strict_edge_line hc i hne ex ey p hp hp' q hq hq' 
lemma actual_unique (hc : cyclicCCW v) {i j : Fin n} {s t : ℝ} (ij : i<j)
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (h : SplitR (region v) A B (edge v i s) (edge v j t)) :
    (A=arcHull v i j s t ∧ B=otherHull v i j s t) ∨ (B=arcHull v i j s t ∧ A=otherHull v i j s t) := by
  obtain ⟨hne,_,_,e⟩:=raw_split_line h.raw
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩:=raw_split_signs h.raw
  have ⟨_,_,a,b⟩:=clipping_from_signs hc ij hs ht hne p hp hp' q hq hq'
  rcases e with ⟨e,f⟩|⟨e,f⟩
  · exact Or.inl ⟨e.trans a.symm,f.trans b.symm⟩
  · exact Or.inr ⟨e.trans a.symm,f.trans b.symm⟩
/-- Standard shoelace formula in the ordered boundary-arc parameterization.
No length extrema, clipping identities, perimeter claims, or numerical
conclusion are included here. -/
def ShoelaceInput : Prop := ∀ {m : ℕ} (p : Fin m→Pt), cyclicCCW p →
  2*areaR (region p)=polygon2 p ∧
  ∀ i j s t, i<j → s∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) 1 →
    2*areaR (arcHull p i j s t)=cap2 p i j s t ∧
    2*areaR (otherHull p i j s t)=polygon2 p-cap2 p i j s t
lemma body_region (f : ShoelaceInput) (h : cyclicCCW v) (p : 0<polygon2 v) : bodyR (region v) :=
  body_pos compact_region (convex_convexHull _ _) (by linarith [(f v h).1])
/-- For arbitrary positive-area convex polygons, every field except the
classical shoelace formula is established above. -/
lemma polygon_facts (f : ShoelaceInput) (h : cyclicCCW v) (p : 0<polygon2 v) :
    PolygonFacts v :=
  ⟨(f v h).1,fun z hz=>boundary_coverage h (body_region f h p) hz,
    fun h' => actual_chord h h', (f v h).2,
    fun i j s t ij hs ht a b=>actual_clip h ij hs ht a b,
    fun i j s t ij hs ht r=>actual_unique h ij hs ht r⟩
end
end GreedyCut
