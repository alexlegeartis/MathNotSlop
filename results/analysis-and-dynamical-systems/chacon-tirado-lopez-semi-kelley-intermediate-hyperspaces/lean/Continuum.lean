import Maximal
namespace Spiral
open Set TopologicalSpace
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

def ringSet (s : Bool) (r : ℝ) : Set P := {p | rad s p=r}
theorem ringSet_eq (s : Bool) (r : ℝ) :
    ringSet s r=(fun z:Circle => embed s r z) '' univ := by
  ext p
  constructor
  · intro hp
    exact ⟨p.2,mem_univ _,by change embed s r p.2=p; rw [←hp]; exact embed_rad s p⟩
  · rintro ⟨z,hz,rfl⟩
    exact rad_embed _ _ _
theorem ringSet_compact (s : Bool) (r : ℝ) : IsCompact (ringSet s r) := by
  rw [ringSet_eq]
  exact isCompact_univ.image ((embed_cont s).comp (continuous_const.prodMk continuous_id))
theorem ringSet_connected (s : Bool) (r : ℝ) : IsConnected (ringSet s r) := by
  rw [ringSet_eq]
  exact isConnected_univ.image _ ((embed_cont s).comp (continuous_const.prodMk continuous_id)).continuousOn

def outerSet (s : Bool) : Set P := outCurve s '' Ici 1
def innerSet (s : Bool) : Set P := inCurve s '' Ici 1
def rings (s : Bool) : Set P := ⋃ m : ℕ,ringSet s (1+radiusOffset (m+1))
theorem side_eq (s : Bool) :
    baseSide s=ringSet s 1∪rings s∪outerSet s∪innerSet s := by
  ext p
  simp [baseSide,ringSet,rings,outerSet,innerSet,or_assoc]

theorem outer_connected (s : Bool) : IsConnected (outerSet s) :=
  isConnected_Ici.image _ (out_cont s).continuousOn
theorem inner_connected (s : Bool) : IsConnected (innerSet s) :=
  isConnected_Ici.image _ (in_cont s).continuousOn

theorem ring_outer_meet (s : Bool) (m : ℕ) :
    (outerSet s∩ringSet s (1+radiusOffset (m+1))).Nonempty := by
  refine ⟨outCurve s (m+1),⟨(m+1),?_ ,rfl⟩,rad_embed _ _ _⟩
  change 1≤(m:ℝ)+1
  have h : 0≤(m:ℝ) := by positivity
  linarith

theorem outer_rings_connected (s : Bool) : IsConnected (outerSet s∪rings s) := by
  have H : IsConnected (⋃ m : ℕ,outerSet s∪ringSet s (1+radiusOffset (m+1))) := by
    apply IsConnected.iUnion_of_chain
    · intro m
      exact IsConnected.union (ring_outer_meet s m) (outer_connected s) (ringSet_connected _ _)
    · intro m
      obtain ⟨x,hx⟩ := (outer_connected s).nonempty
      exact ⟨x,Or.inl hx,Or.inl hx⟩
  have he : (⋃ m : ℕ,outerSet s∪ringSet s (1+radiusOffset (m+1)))=outerSet s∪rings s := by
    ext x
    simp [rings]
    constructor
    · rintro ⟨m,h|h⟩
      · exact Or.inl h
      · exact Or.inr ⟨m,h⟩
    · rintro (h|⟨m,h⟩)
      · exact ⟨0,Or.inl h⟩
      · exact ⟨m,Or.inr h⟩
  rwa [he] at H

theorem ring_limit (s : Bool) (b : Bool) : ringSet s 1⊆closure (if b then outerSet s else innerSet s) := by
  intro p hp
  apply (Metric.mem_closure_iff (α:=P)).mpr
  intro ε hε
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective p.2
  have hu' : ang u=p.2 := hu
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1-u) (c/ε-u))
  have h1 : 1≤u+n := by linarith [lt_of_le_of_lt (le_max_left (1-u) (c/ε-u)) hn]
  have h2 : c/ε<u+n := by linarith [lt_of_le_of_lt (le_max_right (1-u) (c/ε-u)) hn]
  have hoff : radiusOffset (u+n)<ε := by
    rw [offset_of_ge h1]
    apply (div_lt_iff₀ (by linarith : 0<u+n)).mpr
    linarith [(div_lt_iff₀ hε).mp h2]
  cases b
  · refine ⟨inCurve s (u+n),⟨u+n,h1,rfl⟩,?_⟩
    have hangle : (inCurve s (u+n)).2=p.2 := by
      change ang (u+n)=p.2
      rw [ang_add_nat,hu']
    rw [same_angle_dist s hangle.symm]
    change rad s p=1 at hp
    rw [hp,inCurve,rad_embed,show 1-(1-radiusOffset (u+n))=radiusOffset (u+n) by ring,abs_of_nonneg (offset_pos _).le]
    exact hoff
  · refine ⟨outCurve s (u+n),⟨u+n,h1,rfl⟩,?_⟩
    have hangle : (outCurve s (u+n)).2=p.2 := by
      change ang (u+n)=p.2
      rw [ang_add_nat,hu']
    rw [same_angle_dist s hangle.symm]
    change rad s p=1 at hp
    rw [hp,outCurve,rad_embed,show 1-(1+radiusOffset (u+n))= -radiusOffset (u+n) by ring,abs_neg,abs_of_nonneg (offset_pos _).le]
    exact hoff

theorem baseSide_connected (s : Bool) : IsConnected (baseSide s) := by
  have hOut : IsConnected ((outerSet s∪rings s)∪ringSet s 1) :=
    (outer_rings_connected s).subset_closure subset_union_left
      (union_subset subset_closure ((ring_limit s true).trans (closure_mono subset_union_left)))
  have hIn : IsConnected (innerSet s∪ringSet s 1) :=
    (inner_connected s).subset_closure subset_union_left
      (union_subset subset_closure (ring_limit s false))
  obtain ⟨p,hp⟩ := (ringSet_connected s 1).nonempty
  have H := IsConnected.union ⟨p,Or.inr hp,Or.inr hp⟩ hOut hIn
  have he : (outerSet s∪rings s∪ringSet s 1)∪(innerSet s∪ringSet s 1)=baseSide s := by
    rw [side_eq]
    ext p
    simp only [mem_union]
    tauto
  rwa [he] at H

theorem X_connected : IsConnected X := by
  have hb : IsConnected (bridge '' Icc 0 1) :=
    (isConnected_Icc (by norm_num)).image _ bridge_cont.continuousOn
  have h0 : bridge 1∈baseSide false := by
    rw [bridge_end]
    exact Or.inr (Or.inl ⟨0,rad_embed _ _ _⟩)
  have h1 : bridge 0∈baseSide true := by
    rw [bridge_start]
    exact Or.inr (Or.inl ⟨0,rad_embed _ _ _⟩)
  have H : IsConnected (baseSide false∪bridge '' Icc 0 1) :=
    IsConnected.union ⟨bridge 1,h0,⟨1,by norm_num,rfl⟩⟩ (baseSide_connected _) hb
  have H' := IsConnected.union ⟨bridge 0,Or.inr ⟨0,by norm_num,rfl⟩,h1⟩ H (baseSide_connected true)
  simpa [X,union_assoc,union_comm,union_left_comm] using H'

def piece (s : Bool) (m : ℕ) : Set P :=
  (ringSet s (1+radiusOffset (m+1))∪outCurve s '' Icc ((m:ℝ)+1) ((m:ℝ)+2))∪
    inCurve s '' Icc ((m:ℝ)+1) ((m:ℝ)+2)
theorem piece_compact (s : Bool) (m : ℕ) : IsCompact (piece s m) :=
  ((ringSet_compact _ _).union (isCompact_Icc.image (out_cont s))).union (isCompact_Icc.image (in_cont s))

theorem pieces_cover (s : Bool) :
    baseSide s=ringSet s 1∪⋃ m : ℕ,piece s m := by
  ext p
  constructor
  · rintro (h|⟨m,h⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨m,Or.inl (Or.inl h)⟩)
    · let m := ⌊u-1⌋₊
      have hm1 : (m:ℝ)≤u-1 := Nat.floor_le (by linarith)
      have hm2 : u-1<(m:ℝ)+1 := Nat.lt_floor_add_one _
      exact Or.inr (mem_iUnion.mpr ⟨m,Or.inl (Or.inr ⟨u,⟨by linarith,by linarith⟩,rfl⟩)⟩)
    · let m := ⌊u-1⌋₊
      have hm1 : (m:ℝ)≤u-1 := Nat.floor_le (by linarith)
      have hm2 : u-1<(m:ℝ)+1 := Nat.lt_floor_add_one _
      exact Or.inr (mem_iUnion.mpr ⟨m,Or.inr ⟨u,⟨by linarith,by linarith⟩,rfl⟩⟩)
  · rintro (h|h)
    · exact Or.inl h
    · obtain ⟨m,hm⟩ := mem_iUnion.mp h
      rcases hm with ((h|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩)
      · exact Or.inr (Or.inl ⟨m,h⟩)
      · have hm0 : 0≤(m:ℝ) := by positivity
        exact Or.inr (Or.inr (Or.inl ⟨u,by linarith [hu.1],rfl⟩))
      · have hm0 : 0≤(m:ℝ) := by positivity
        exact Or.inr (Or.inr (Or.inr ⟨u,by linarith [hu.1],rfl⟩))

theorem piece_near {s : Bool} {m : ℕ} {p : P} (hp : p∈piece s m) :
    ∃ q∈ringSet s 1, dist p q≤radiusOffset (m+1) := by
  let q := embed s 1 p.2
  refine ⟨q,rad_embed _ _ _,?_⟩
  rw [same_angle_dist s (show p.2=q.2 from rfl)]
  dsimp [q]; rw [rad_embed]
  rcases hp with ((h|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩)
  · change rad s p=1+radiusOffset (m+1) at h
    rw [h,show 1+radiusOffset (m+1)-1=radiusOffset (m+1) by ring,abs_of_nonneg (offset_pos _).le]
  · simp only [outCurve,rad_embed]
    rw [show 1+radiusOffset u-1=radiusOffset u by ring,abs_of_nonneg (offset_pos _).le]
    exact offset_mono hu.1
  · simp only [inCurve,rad_embed]
    rw [show 1-radiusOffset u-1= -radiusOffset u by ring,abs_neg,abs_of_nonneg (offset_pos _).le]
    exact offset_mono hu.1

theorem baseSide_closed (s : Bool) : IsClosed (baseSide s) := by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro p hp
  rw [pieces_cover] at hp
  have hM : p∉ringSet s 1 := fun h => hp (Or.inl h)
  obtain ⟨ε,hε,hεM⟩ := Metric.isOpen_iff.mp (ringSet_compact s 1).isClosed.isOpen_compl p hM
  obtain ⟨N,hN⟩ := offset_small (show 0<ε/2 by linarith)
  let T : Set P := ⋃ m∈(Finset.range N:Set ℕ),piece s m
  have hTc : IsCompact T := (Finset.range N).finite_toSet.isCompact_biUnion (fun m _ => piece_compact s m)
  have hT : p∉T := by
    intro h
    obtain ⟨m,h⟩ := mem_iUnion.mp h
    obtain ⟨hm,h⟩ := mem_iUnion.mp h
    exact hp (Or.inr (mem_iUnion.mpr ⟨m,h⟩))
  obtain ⟨d,hd,hdT⟩ := Metric.isOpen_iff.mp hTc.isClosed.isOpen_compl p hT
  refine ⟨min (ε/2) d,lt_min (by linarith) hd,?_⟩
  intro q hq
  have hqp : dist q p<min (ε/2) d := Metric.mem_ball.mp hq
  have hd' := hqp.trans_le (min_le_right _ _)
  have he' := hqp.trans_le (min_le_left _ _)
  intro h
  rw [pieces_cover] at h
  rcases h with h|h
  · exact (hεM (Metric.mem_ball.mpr (by linarith))) h
  · obtain ⟨m,hm⟩ := mem_iUnion.mp h
    by_cases hN' : m<N
    · exact (hdT (Metric.mem_ball.mpr hd')) (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨Finset.mem_range.mpr hN',hm⟩⟩)
    · obtain ⟨r,hr,hqr⟩ := piece_near hm
      have hrd : dist r p<ε := by
        have H := dist_triangle r q p
        rw [dist_comm r q] at H
        linarith [hN m (by omega)]
      exact (hεM (Metric.mem_ball.mpr hrd)) hr

theorem baseSide_compact (s : Bool) : IsCompact (baseSide s) := by
  let box : Set P := Icc 0 4 ×ˢ (univ:Set Circle)
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_univ
  apply hbox.of_isClosed_subset (baseSide_closed s)
  intro p hp
  have H := base_bounds hp
  change p.1∈Icc (0:ℝ) 4 ∧ p.2∈(univ:Set Circle)
  refine ⟨⟨?_,?_⟩,mem_univ _⟩
  · cases s <;> simp [rad] at H <;> linarith [H.1,H.2,c_lt]
  · cases s <;> simp [rad] at H <;> linarith [H.1,H.2,c_lt]
theorem X_compact : IsCompact X :=
  ((baseSide_compact _).union (baseSide_compact _)).union (isCompact_Icc.image bridge_cont)

theorem X_radius_pos {p : P} (hp : p∈X) : 0<p.1 := by
  rcases hp with ((h|h)|⟨u,hu,rfl⟩)
  · have H := base_bounds h
    change 1-c≤p.1 ∧ p.1≤1+c at H
    linarith [H.1,c_lt]
  · have H := base_bounds h
    change 1-c≤4-p.1 ∧ 4-p.1≤1+c at H
    linarith [H.2,c_lt]
  · have H := bridge_bounds hu false
    change 1+c≤(bridge u).1 ∧ (bridge u).1≤3-c at H
    linarith [H.1,c_pos]

theorem X_nondegenerate : ∃ p∈X, ∃ q∈X, p≠q := by
  refine ⟨circleCurve false 1 0,circle_in_X _ _,circleCurve true 1 0,circle_in_X _ _,?_⟩
  intro h
  have H := congrArg Prod.fst h
  norm_num [circleCurve,embed] at H

def XX : H := ⟨⟨X,X_compact⟩,X_connected.nonempty⟩
theorem Fullset_compact : IsCompact Fullset := NonemptyCompacts.isCompact_subsets_of_isCompact X_compact
theorem Fullset_connected : IsConnected Fullset := by
  refine ⟨⟨XX,show X⊆X from subset_rfl⟩,?_⟩
  change IsPreconnected (Iic XX)
  exact NonemptyCompacts.isPreconnected_Iic X_connected.isPreconnected

#print axioms X_compact
#print axioms X_connected
#print axioms Fullset_connected
end
end Spiral
