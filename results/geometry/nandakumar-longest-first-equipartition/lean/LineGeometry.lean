import Boundary
import Mathlib.Analysis.Convex.Join

-- HullSide
namespace GreedyCut
open Set
noncomputable section
lemma side_mix (x y a b : Pt) (s : ℝ) :
    side x y (mix a b s)=(1-s)*side x y a+s*side x y b := by simp [side,mix,det]; ring
lemma side_swap (x y z : Pt) : side x y z = -side y x z := by simp [side,det]; ring
lemma side_self (x y : Pt) : side x y x=0 ∧ side x y y=0 := by
  constructor <;> simp [side,det,mul_comm]
lemma side_affine (x y a b : Pt) {c d : ℝ} (h : c+d=1) :
    side x y (c • a+d • b)=c*side x y a+d*side x y b := by
  have E : c=1-d := by linarith
  subst c
  simp [side,det]
  ring
lemma side_hull {S : Set Pt} {x y : Pt} (h : ∀ z∈S, 0≤side x y z) :
    ∀ z∈convexHull ℝ S,0≤side x y z := by
  apply convexHull_min h
  intro a ha b hb c d hc hd hcd
  change 0≤side x y (c • a+d • b)
  rw [side_affine _ _ _ _ hcd]
  exact add_nonneg (mul_nonneg hc ha) (mul_nonneg hd hb)
lemma side_hull_neg {S : Set Pt} {x y : Pt} (h : ∀ z∈S, side x y z≤0) :
    ∀ z∈convexHull ℝ S,side x y z≤0 := by
  have H := side_hull (x:=y) (y:=x) (S:=S) (fun z hz=>by rw [side_swap]; exact neg_nonneg.mpr (h z hz))
  intro z hz
  have e := H z hz
  rw [side_swap y x] at e
  linarith
variable {n : ℕ} {v : Fin n → Pt}
lemma poly_side (h : cyclicCCW v) (i : Fin n) (z : Pt) (hz : z∈region v) :
    0≤side (v i) (v (next i)) z := by
  apply side_hull _ z hz
  rintro _ ⟨k,rfl⟩
  by_cases e : k=i
  · subst k; rw [(side_self _ _).1]
  by_cases e' : k=next i
  · subst k; rw [(side_self _ _).2]
  exact (edgeSide h i k e e').le
lemma edge_in_region (i : Fin n) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : edge v i s∈region v :=
  (convex_convexHull ℝ _).segment_subset (vertex_region _) (vertex_region _) (edge_segment i s hs)
lemma edge_side_zero (i : Fin n) (s : ℝ) : side (v i) (v (next i)) (edge v i s)=0 := by
  unfold edge
  rw [side_mix,(side_self _ _).1,(side_self _ _).2]
  ring
lemma arc_sides (h : cyclicCCW v) {i j : Fin n} {s t : ℝ} (ij : i<j)
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    (∀ z∈arcHull v i j s t,side (edge v i s) (edge v j t) z≤0) ∧
    (∀ z∈otherHull v i j s t,0≤side (edge v i s) (edge v j t) z) := by
  constructor
  · apply side_hull_neg
    rintro z (rfl|rfl|⟨k,hk,rfl⟩)
    · rw [(side_self _ _).1]
    · rw [(side_self _ _).2]
    · exact (arcSide h ij hs ht k).1 hk
  · apply side_hull
    rintro z (rfl|rfl|⟨k,hk,rfl⟩)
    · rw [(side_self _ _).1]
    · rw [(side_self _ _).2]
    · exact (arcSide h ij hs ht k).2 hk
lemma arc_region {i j : Fin n} {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    arcHull v i j s t ⊆ region v ∧ otherHull v i j s t ⊆ region v := by
  constructor
  all_goals
    apply convexHull_min _ (convex_convexHull _ _)
    rintro z (rfl|rfl|⟨k,_,rfl⟩)
    · exact edge_in_region i hs
    · exact edge_in_region j ht
    · exact vertex_region _
lemma arc_endpoints (i j : Fin n) (s t : ℝ) :
    segment ℝ (edge v i s) (edge v j t) ⊆ arcHull v i j s t ∩ otherHull v i j s t := by
  apply (convex_convexHull ℝ _).inter (convex_convexHull ℝ _) |>.segment_subset
  · exact ⟨subset_convexHull ℝ _ (Or.inl rfl),subset_convexHull ℝ _ (Or.inl rfl)⟩
  · exact ⟨subset_convexHull ℝ _ (Or.inr (Or.inl rfl)),subset_convexHull ℝ _ (Or.inr (Or.inl rfl))⟩
lemma region_join (i j : Fin n) (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    region v=convexJoin ℝ (arcHull v i j s t) (otherHull v i j s t) := by
  have Ax : (arcHull v i j s t).Nonempty :=
    ⟨_,(arc_endpoints (v:=v) i j s t (left_mem_segment ℝ _ _)).1⟩
  have Bx : (otherHull v i j s t).Nonempty :=
    ⟨_,(arc_endpoints (v:=v) i j s t (left_mem_segment ℝ _ _)).2⟩
  have E := (convex_convexHull ℝ (insert (edge v i s) (insert (edge v j t) (v '' Ioc i j)))).convexHull_union
      (convex_convexHull ℝ (insert (edge v i s) (insert (edge v j t) (v '' (Ioc i j)ᶜ)))) Ax Bx
  change convexHull ℝ (arcHull v i j s t ∪ otherHull v i j s t) = convexJoin ℝ (arcHull v i j s t) (otherHull v i j s t) at E
  rw [←E]
  apply subset_antisymm
  · apply convexHull_mono
    rintro _ ⟨k,rfl⟩
    by_cases hk : k∈Ioc i j
    · exact Or.inl (subset_convexHull ℝ _ (Or.inr (Or.inr ⟨k,hk,rfl⟩)))
    · exact Or.inr (subset_convexHull ℝ _ (Or.inr (Or.inr ⟨k,hk,rfl⟩)))
  · exact convexHull_min (union_subset (arc_region hs ht).1 (arc_region hs ht).2) (convex_convexHull _ _)
end
end GreedyCut

-- JoinClip
namespace GreedyCut
open Set
lemma seg_of_mix (x y : Pt) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : mix x y t∈segment ℝ x y := by
  refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
  ext <;> simp [mix]
lemma seg_mix {x y z : Pt} (hz : z∈segment ℝ x y) :
    ∃ t∈Icc (0:ℝ) 1, z=mix x y t := by
  obtain ⟨a,b,ha,hb,e,rfl⟩:=hz
  refine ⟨b,⟨hb,by linarith⟩,?_⟩
  have E : a=1-b := by linarith
  subst a
  ext <;> simp [mix]
lemma mix_mix_left (a b : Pt) (s t : ℝ) :
    mix a (mix a b s) t=mix a b (s*t) := by ext <;> simp [mix] <;> ring
lemma mix_mix_right (a b : Pt) (s t : ℝ) :
    mix (mix a b s) b t=mix a b (s+(1-s)*t) := by ext <;> simp [mix] <;> ring
/-- If the hyperplane cuts a convex join and the line section is already in both
parts, the join is precisely their union. -/
lemma clips_of_line {A B K : Set Pt} {x y : Pt}
    (a : Convex ℝ A) (b : Convex ℝ B) (an : A.Nonempty) (bn : B.Nonempty)
    (hK : K=convexJoin ℝ A B)
    (sa : ∀ z∈A,side x y z≤0) (sb : ∀ z∈B,0≤side x y z)
    (seam : ∀ z∈K, side x y z=0 → z∈A∩B) :
    A∪B=K := by
  have aa : A⊆K := by rw [hK]; exact subset_convexJoin_left bn
  have bb : B⊆K := by rw [hK]; exact subset_convexJoin_right an
  refine subset_antisymm (union_subset aa bb) ?_
  intro z hz
  rw [hK] at hz
  obtain ⟨p,hp,q,hq,hz⟩:=mem_convexJoin.mp hz
  obtain ⟨t,ht,rfl⟩:=seg_mix hz
  have H := sa _ hp
  have J := sb _ hq
  by_cases e0 : side x y p=0
  · have hpb := (seam p (aa hp) e0).2
    exact Or.inr (b.segment_subset hpb hq (seg_of_mix _ _ ht))
  by_cases e1 : side x y q=0
  · have hqa := (seam q (bb hq) e1).1
    exact Or.inl (a.segment_subset hp hqa (seg_of_mix _ _ ht))
  let r := -side x y p/(side x y q-side x y p)
  have dp : 0<side x y q-side x y p := by linarith [lt_of_le_of_ne H e0,lt_of_le_of_ne J (Ne.symm e1)]
  have hr0 : 0<r := div_pos (by linarith [lt_of_le_of_ne H e0]) dp
  have hr1 : r<1 := (div_lt_one dp).mpr (by linarith [lt_of_le_of_ne J (Ne.symm e1)])
  have hr := seg_of_mix p q ⟨hr0.le,hr1.le⟩
  have hz0 : side x y (mix p q r)=0 := by
    rw [side_mix]; dsimp [r]; field_simp; ring
  have hk : mix p q r∈K := by rw [hK]; exact mem_convexJoin.mpr ⟨_,hp,_,hq,hr⟩
  have S := seam _ hk hz0
  by_cases htr : t≤r
  · have T : t/r∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hr0.le,(div_le_one hr0).mpr htr⟩
    have L := a.segment_subset hp S.1 (seg_of_mix _ _ T)
    rw [mix_mix_left, mul_div_cancel₀ _ hr0.ne'] at L
    exact Or.inl L
  · have dr : 0<1-r := sub_pos.mpr hr1
    have T : (t-r)/(1-r)∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) dr.le,(div_le_one dr).mpr (by linarith [ht.2])⟩
    have L := b.segment_subset S.2 hq (seg_of_mix _ _ T)
    rw [mix_mix_right,mul_div_cancel₀ _ dr.ne'] at L
    have E : r+(t-r)=t := by ring
    rw [E] at L
    exact Or.inr L
end GreedyCut

-- Coincide
namespace GreedyCut
open Set
variable {n : ℕ} {v : Fin n → Pt}
lemma line_mix {a b z : Pt} (hne : a ≠ b) (h : side a b z = 0) :
    ∃ t : ℝ, z = mix a b t := by
  let r : Pt := (-(b.2-a.2), b.1-a.1)
  have nz : lenSq b a ≠ 0 := fun e => hne ((len_eq_zero b a).mp e).symm
  let t := (b.1-a.1)*(z.1-a.1)+(b.2-a.2)*(z.2-a.2)
  have d : lenSq b a • (z-a) = t • (b-a) + side a b z • r := by
    ext <;> simp [t,side,det,r,lenSq] <;> ring
  rw [h,zero_smul,add_zero] at d
  refine ⟨t / lenSq b a,?_⟩
  rw [mix_eq,div_eq_inv_mul,← smul_smul,← d,inv_smul_smul₀ nz]; abel
lemma edge_coincidence (h : cyclicCCW v) {i j : Fin n} {s t : ℝ} (ij : i<j)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (eq : edge v i s = edge v j t) :
    (j=next i ∧ s=1 ∧ t=0) ∨ (i.val=0 ∧ j.val+1=n ∧ s=0 ∧ t=1) := by
  have h3 := h.1
  have ni := nxt i
  have nj := nxt j
  have a := edge_side_zero (v:=v) i s
  have b := edge_side_zero (v:=v) j t
  rw [eq,edge,side_mix] at a
  rw [← eq,edge,side_mix] at b
  have u := hs.1
  have w := ht.2
  by_cases e : j=next i
  · have p := edgeSide h i (next j) (by omega) (by omega)
    have q := edgeSide h j i (by omega) (by omega)
    rw [show side (v i) (v (next i)) (v j) = 0 by rw [e]; exact (side_self _ _).2,
        mul_zero,zero_add] at a
    rw [show side (v j) (v (next j)) (v (next i)) = 0 by rw [← e]; exact (side_self _ _).1,
        mul_zero,add_zero] at b
    exact Or.inl ⟨e,by linarith [(mul_eq_zero.mp b).resolve_right q.ne'],
      (mul_eq_zero.mp a).resolve_right p.ne'⟩
  · have p := edgeSide h i j (by omega) e
    have q := edgeSide h j (next i) (by omega) (by omega)
    have r : next j = i := by
      by_contra ne
      have f := edgeSide h i (next j) ne (by omega)
      rcases lt_or_eq_of_le w with lt|et
      · linarith [mul_nonneg ht.1 f.le, mul_pos (sub_pos.mpr lt) p]
      · rw [et] at a; norm_num at a; linarith
    rw [r,(side_self _ _).1,mul_zero,add_zero] at a
    rw [show side (v j) (v (next j)) (v i) = 0 by rw [r]; exact (side_self _ _).2,
      mul_zero,zero_add] at b
    exact Or.inr ⟨by omega,by omega,(mul_eq_zero.mp b).resolve_right q.ne',
      by linarith [(mul_eq_zero.mp a).resolve_right p.ne']⟩
end GreedyCut

-- LineSection
namespace GreedyCut
open Set
open scoped Topology
noncomputable section
lemma side_perturb {S : Set Pt} {a b z : Pt} (hn : a≠b) (hz : z∈interior S)
    (he : side a b z=0) : (∃ p∈S,side a b p<0) ∧ (∃ q∈S,0<side a b q) := by
  let r : Pt := (-(b.2-a.2),b.1-a.1)
  have hc : Continuous (fun t : ℝ=>z+t • r) := by fun_prop
  have E : z+(0:ℝ) • r ∈ interior S := by simpa using hz
  have P := (hc.continuousAt (x := (0:ℝ))).preimage_mem_nhds (isOpen_interior.mem_nhds E)
  obtain ⟨ε,hε,H⟩:=Metric.mem_nhds_iff.mp P
  have hf (t : ℝ) : side a b (z+t • r)=t*lenSq b a := by
    have H : side a b (z+t • r)=side a b z + t*lenSq b a := by
      simp [r,side,det,lenSq]; ring
    rw [H,he,zero_add]
  have hl : 0<lenSq b a := lt_of_le_of_ne (length_nonneg _ _) (fun e=>hn ((len_eq_zero b a).mp e.symm).symm)
  constructor
  · have hh : -(ε/2)∈Metric.ball (0:ℝ) ε := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (by linarith)]; linarith
    refine ⟨_,interior_subset (H hh),?_⟩
    rw [hf]
    exact mul_neg_of_neg_of_pos (by linarith) hl
  · have hh : ε/2∈Metric.ball (0:ℝ) ε := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith
    refine ⟨_,interior_subset (H hh),?_⟩
    rw [hf]
    exact mul_pos (by linarith) hl
lemma strict_side {A B : Set Pt} {x y : Pt} (hne : x≠y) (a : bodyR A) (b : bodyR B)
    (sa : ∀ z∈A,side x y z≤0) (sb : ∀ z∈B,0≤side x y z) :
    (∃ p∈A,side x y p<0) ∧ (∃ q∈B,0<side x y q) := by
  obtain ⟨p,hp⟩:=a.2.2
  obtain ⟨q,hq⟩:=b.2.2
  have P := sa p (interior_subset hp)
  have Q := sb q (interior_subset hq)
  constructor
  · rcases lt_or_eq_of_le P with t|t
    · exact ⟨p,interior_subset hp,t⟩
    · exact ((side_perturb hne hp t).2.elim (fun q hq=>(not_lt_of_ge (sa q hq.1) hq.2).elim))
  · rcases lt_or_eq_of_le Q with t|t
    · exact ⟨q,interior_subset hq,t⟩
    · exact ((side_perturb hne hq t.symm).1.elim (fun p hp=>(not_lt_of_ge (sb p hp.1) hp.2).elim))
variable {n : ℕ} {v : Fin n → Pt}
lemma edge_distinct (h : cyclicCCW v) (i : Fin n) : v i≠v (next i) := by
  have H := nxt i
  have hn := h.1
  apply h.2.1.ne
  omega
lemma strict_edge_line (h : cyclicCCW v) (k : Fin n) {x y : Pt} (hne : x≠y)
    (hx : side (v k) (v (next k)) x=0) (hy : side (v k) (v (next k)) y=0)
    (p : Pt) (hp : p∈region v) (hn : side x y p<0)
    (q : Pt) (hq : q∈region v) (hpos : 0<side x y q) : False := by
  obtain ⟨s,rfl⟩:=line_mix (edge_distinct h k) hx
  obtain ⟨t,rfl⟩:=line_mix (edge_distinct h k) hy
  have coef (z : Pt) : side (mix (v k) (v (next k)) s) (mix (v k) (v (next k)) t) z
      = (t-s)*side (v k) (v (next k)) z := by simp [side,mix,det]; ring
  rw [coef] at hn hpos
  by_cases he : s≤t
  · exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr he) (poly_side h k p hp)) hn)
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (poly_side h k q hq)) hpos)
lemma line_section (h : cyclicCCW v) {i j : Fin n} {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (hne : edge v i s≠edge v j t)
    (p : Pt) (hp : p∈region v) (hn : side (edge v i s) (edge v j t) p<0)
    (q : Pt) (hq : q∈region v) (hqpos : 0<side (edge v i s) (edge v j t) q) :
    ∀ z∈region v,side (edge v i s) (edge v j t) z=0 → z∈segment ℝ (edge v i s) (edge v j t) := by
  let x := edge v i s
  let y := edge v j t
  have hy : 0<side (v i) (v (next i)) y := by
    refine lt_of_le_of_ne (poly_side h i y (edge_in_region j ht)) ?_
    intro z
    exact strict_edge_line h i hne (edge_side_zero i s) z.symm p hp hn q hq hqpos
  have hx : 0<side (v j) (v (next j)) x := by
    refine lt_of_le_of_ne (poly_side h j x (edge_in_region i hs)) ?_
    intro z
    exact strict_edge_line h j hne z.symm (edge_side_zero j t) p hp hn q hq hqpos
  intro z hz h0
  obtain ⟨u,rfl⟩:=line_mix hne h0
  have l := poly_side h i (mix x y u) hz
  have r := poly_side h j (mix x y u) hz
  rw [side_mix,show side (v i) (v (next i)) x=0 from edge_side_zero i s,mul_zero,zero_add] at l
  rw [side_mix,show side (v j) (v (next j)) y=0 from edge_side_zero j t,mul_zero,add_zero] at r
  exact seg_of_mix x y ⟨nonneg_of_mul_nonneg_left l hy,sub_nonneg.mp (nonneg_of_mul_nonneg_left r hx)⟩
lemma frontier_ends (h : cyclicCCW v) (hb : bodyR (region v)) {x y : Pt}
    (hne : x≠y) (hx : x∈region v) (hy : y∈region v)
    (p : Pt) (hp : p∈region v) (hn : side x y p<0)
    (q : Pt) (hq : q∈region v) (hpos : 0<side x y q) :
    frontier (region v) ∩ segment ℝ x y ⊆ {x,y} := by
  rintro z ⟨hz,hs⟩
  obtain ⟨t,ht,rfl⟩:=seg_mix hs
  by_cases h0 : t=0
  · simp [h0,mix_zero]
  by_cases h1 : t=1
  · simp [h1,mix_one]
  obtain ⟨k,s,hs,e⟩:=boundary_coverage h hb hz
  have H := edge_side_zero (v:=v) k s
  rw [←e,side_mix] at H
  have Hx := poly_side h k x hx
  have Hy := poly_side h k y hy
  have ht0 : 0<t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have ht1 : 0<1-t := by linarith [lt_of_le_of_ne ht.2 h1]
  have ex : side (v k) (v (next k)) x=0 := by
    by_contra he
    have P := mul_pos ht1 (lt_of_le_of_ne Hx (Ne.symm he))
    linarith [mul_nonneg ht.1 Hy]
  have ey : side (v k) (v (next k)) y=0 := by
    by_contra he
    have P := mul_pos ht0 (lt_of_le_of_ne Hy (Ne.symm he))
    linarith [mul_nonneg ht1.le Hx]
  exact (strict_edge_line h k hne ex ey p hp hn q hq hpos).elim
end
end GreedyCut
