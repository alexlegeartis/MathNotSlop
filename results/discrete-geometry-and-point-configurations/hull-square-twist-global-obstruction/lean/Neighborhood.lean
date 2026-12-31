import Obstruction

namespace SquareTwist

open Set Metric
open scoped Topology

def liftedCrease (e : CreaseID) : AllEdge := ⟨e.val,by omega⟩
lemma liftedCrease_eq (e : CreaseID) : wholeEdge (liftedCrease e)=(crease e).full.edge := by
  simp [wholeEdge,liftedCrease,e.isLt]

lemma edgeSeg_closed (e : Edge) : IsClosed {p : P | edgeSeg e p} := by
  have he : {p : P | edgeSeg e p}=(mix (rp e.a) (rp e.b)) '' Icc 0 1 := by
    ext p; constructor
    · rintro ⟨t,ht,ht1,rfl⟩; exact ⟨t,⟨ht,ht1⟩,rfl⟩
    · rintro ⟨t,⟨ht,ht1⟩,rfl⟩; exact ⟨t,ht,ht1,rfl⟩
  rw [he]; exact (isCompact_Icc.image (mix_continuous _ _)).isClosed

/-- The nonincident segments have an open complement containing the vertex. -/
def avoidSet (v : ZP) : Set P := ⋃ e : CreaseID, if incident v e then ∅ else {p : P | edgeSeg (crease e).full.edge p}
lemma avoid_closed (v : ZP) : IsClosed (avoidSet v) := by
  unfold avoidSet; apply isClosed_iUnion_of_finite
  intro e; split <;> first | exact isClosed_empty | exact edgeSeg_closed _

lemma diamond_avoids (p i : Fin 4) : rp (diamondVertex p i)∉avoidSet (diamondVertex p i) := by
  intro hp
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp hp
  by_cases h : incident (diamondVertex p i) e
  · simp [h] at he
  · simp only [if_neg h] at he
    rcases edgeSeg_cases he with ⟨w,hw,heq⟩|hopen
    · have h' := rp_injective heq; subst w
      exact h (hw.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))
    · have hn := no_vertex_on_open_edge (liftedCrease e) (liftedCrease (rayEdge p i 0))
        (diamondVertex p i) (by
          rw [liftedCrease_eq]
          exact ((exact_rays p i 0).2.1).elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))
      rw [liftedCrease_eq] at hn
      exact hn hopen

def rayPoint (v d : ZP) (s : ℝ) : P := ((v.1:ℝ)+s*(d.1:ℝ),(v.2:ℝ)+s*(d.2:ℝ))
def OnRay (v d : ZP) (x : P) : Prop := ∃ s : ℝ, 0≤s ∧ x=rayPoint v d s

lemma seg_ray_parameter (v d : ZP) {n : ℤ} (hn : 0<n) (x : P) :
    seg (rp v) (rp (addZ v (smulZ n d))) x ↔ ∃ s : ℝ,0≤s ∧ s≤(n:ℝ) ∧ x=rayPoint v d s := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨t,ht,ht1,rfl⟩
    refine ⟨t*n,mul_nonneg ht hn'.le,?_,Prod.ext ?_ ?_⟩
    · exact mul_le_of_le_one_left hn'.le ht1
    · simp [rp,addZ,smulZ,mix,rayPoint]; ring
    · simp [rp,addZ,smulZ,mix,rayPoint]; ring
  · rintro ⟨s,hs,hsn,rfl⟩
    refine ⟨s/n,div_nonneg hs hn'.le,(div_le_one hn').mpr hsn,Prod.ext ?_ ?_⟩
    · simp [rp,addZ,smulZ,mix,rayPoint]; field_simp [hn'.ne']; ring
    · simp [rp,addZ,smulZ,mix,rayPoint]; field_simp [hn'.ne']; ring

lemma ray_edge_param (p i r : Fin 4) (x : P) : edgeSeg (crease (rayEdge p i r)).full.edge x ↔
    ∃ s : ℝ, 0≤s ∧ s≤(rayLength p i r:ℝ) ∧ x=rayPoint (diamondVertex p i) (rayDir p i r) s := by
  have h := exact_rays p i r
  let e := rayEdge p i r
  let v := diamondVertex p i
  have he : edgeSeg (crease e).full.edge x ↔ seg (rp v) (rp (other v e)) x := by
    by_cases ha : (crease e).full.edge.a=v
    · simp [edgeSeg,other,ha]
    · have hb : (crease e).full.edge.b=v := h.2.1.resolve_left ha
      simp only [other,if_neg ha,edgeSeg,hb]
      exact seg_swap
  rw [he,h.2.2.2]
  exact seg_ray_parameter v (rayDir p i r) h.1 x

lemma octant_max_abs (r : Fin 8) : max |((octant r).1:ℝ)| |((octant r).2:ℝ)|=1 := by
  fin_cases r <;> norm_num [octant]

lemma ray_distance (p i r : Fin 4) {s : ℝ} (hs : 0≤s) :
    dist (rayPoint (diamondVertex p i) (rayDir p i r) s) (rp (diamondVertex p i))=s := by
  simp only [Prod.dist_eq,Real.dist_eq,rayPoint,rp,add_sub_cancel_left,abs_mul,abs_of_nonneg hs]
  rw [←mul_max_of_nonneg _ _ hs,rayDir,octant_max_abs,mul_one]

lemma diamond_near_sheet {p i : Fin 4} {x : P} (hx : dist x (rp (diamondVertex p i))<1) : Paper x := by
  have h : 1≤(diamondVertex p i).1 ∧ (diamondVertex p i).1≤19 ∧ 1≤(diamondVertex p i).2 ∧ (diamondVertex p i).2≤19 := by
    fin_cases p <;> fin_cases i <;> decide
  have h1 : (1:ℝ)≤((diamondVertex p i).1:ℝ) := by exact_mod_cast h.1
  have h2 : ((diamondVertex p i).1:ℝ)≤19 := by exact_mod_cast h.2.1
  have h3 : (1:ℝ)≤((diamondVertex p i).2:ℝ) := by exact_mod_cast h.2.2.1
  have h4 : ((diamondVertex p i).2:ℝ)≤19 := by exact_mod_cast h.2.2.2
  simp only [Prod.dist_eq,Real.dist_eq,rp,max_lt_iff,abs_lt] at hx
  unfold Paper; exact ⟨by linarith [hx.1.1],by linarith [hx.1.2],by linarith [hx.2.1],by linarith [hx.2.2]⟩

/-- On a genuine neighborhood of each actual interior vertex the crease graph
is precisely its four rays, with their actual M/V labels. There are no hidden
intersections or other creases in that neighborhood. -/
theorem actual_local_rays (p i : Fin 4) : ∃ ε : ℝ, 0<ε ∧ ∀ x : P,
    dist x (rp (diamondVertex p i))<ε → Paper x ∧
      ∀ m : MV, foldedCreaseUnion m x ↔ ∃ r : Fin 4, rayMV r=m ∧ OnRay (diamondVertex p i) (rayDir p i r) x := by
  have hopen := (avoid_closed (diamondVertex p i)).isOpen_compl
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hopen (rp (diamondVertex p i)) (diamond_avoids p i)
  let ε := min δ 1
  have he : 0<ε := lt_min hδ zero_lt_one
  refine ⟨ε,he,?_⟩
  intro x hx
  have hxδ : dist x (rp (diamondVertex p i))<δ := hx.trans_le (min_le_left _ _)
  have hx1 : dist x (rp (diamondVertex p i))<1 := hx.trans_le (min_le_right _ _)
  refine ⟨diamond_near_sheet hx1,?_⟩
  intro m; constructor
  · rintro ⟨e,hm,hseg⟩
    have hi : incident (diamondVertex p i) e := by
      by_contra hn
      have hxavoid : x∈avoidSet (diamondVertex p i) := Set.mem_iUnion.mpr ⟨e,by simpa [hn] using hseg⟩
      exact (hd hxδ) hxavoid
    obtain ⟨r,rfl⟩ := (ray_incident_exact p i e).mp hi
    obtain ⟨s,hs,_,hxs⟩ := (ray_edge_param p i r x).mp hseg
    exact ⟨r,((exact_rays p i r).2.2.1).symm.trans hm,⟨s,hs,hxs⟩⟩
  · rintro ⟨r,hm,s,hs,rfl⟩
    refine ⟨rayEdge p i r,((exact_rays p i r).2.2.1).trans hm,?_⟩
    apply (ray_edge_param p i r _).mpr
    have hl : (1:ℤ)≤rayLength p i r := by have hp := (exact_rays p i r).1; omega
    have hl' : (1:ℝ)≤(rayLength p i r:ℝ) := by exact_mod_cast hl
    rw [ray_distance p i r hs] at hx1
    exact ⟨s,hs,hx1.le.trans hl',rfl⟩

end SquareTwist
