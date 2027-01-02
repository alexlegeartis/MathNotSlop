import Assemble
namespace RationalSeq
open Set Filter Topology
noncomputable section
lemma meet_eventually {Y : Type*} [TopologicalSpace Y] (f : Y→K C) (hf : Continuous f)
    (y : Y) (d : ℕ) : ∀ᶠ z in 𝓝 y, ∀ u, meet (f z) d u ↔ meet (f y) d u := by
  have H := (Metric.tendsto_nhds.mp (hf.continuousAt : ContinuousAt f y)) ((1/2:ℝ)^d) (by positivity)
  filter_upwards [H] with z hz
  have hd : Metric.hausdorffDist (f z : Set C) (f y : Set C) < (1/2:ℝ)^d := hz
  have hn := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (f z).nonempty (f y).nonempty (f z).isCompact.isBounded (f y).isCompact.isBounded
  intro u
  constructor
  · rintro ⟨x,hx,hu⟩
    obtain ⟨v,hv,hxv⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hd hn
    have hc : x ∈ PiNat.cylinder v d := PiNat.mem_cylinder_iff_dist_le.mpr hxv.le
    exact ⟨v,hv,fun i hi=>(hc i hi).symm.trans (hu i hi)⟩
  · rintro ⟨v,hv,hu⟩
    obtain ⟨x,hx,hxv⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hv hd hn
    have hc : x ∈ PiNat.cylinder v d := PiNat.mem_cylinder_iff_dist_le.mpr hxv.le
    exact ⟨x,hx,fun i hi=>(hc i hi).trans (hu i hi)⟩
lemma meet_map {S T : Set C} {d : ℕ} (h : ∀ u, meet S d u ↔ meet T d u)
    {f g : C→C} (hfg : ∀ u v, u∈PiNat.cylinder v d → f u∈PiNat.cylinder (g v) d) :
    ∀ a, meet (f '' S) d a ↔ meet (g '' T) d a := by
  intro a
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,ha⟩
    obtain ⟨v,hv,hvu⟩ := (h u).mp ⟨u,hu,PiNat.self_mem_cylinder u d⟩
    have hc := hfg u v ((PiNat.mem_cylinder_comm u v d).mp hvu)
    exact ⟨g v,⟨v,hv,rfl⟩,fun i hi=>(hc i hi).symm.trans (ha i hi)⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,ha⟩
    obtain ⟨u,hu,huv⟩ := (h v).mpr ⟨v,hv,PiNat.self_mem_cylinder v d⟩
    have hc := hfg u v huv
    exact ⟨f u,⟨u,hu,rfl⟩,fun i hi=>(hc i hi).trans (ha i hi)⟩
lemma delay_match {u v : C} {b d : ℕ} (h : u∈PiNat.cylinder v d) :
    delay b u∈PiNat.cylinder (delay b v) d := by
  intro k hk
  unfold delay
  split_ifs
  · rfl
  · exact h _ (by omega)
lemma branch_match {a c u v : C} {b d : ℕ} (ha : a∈PiNat.cylinder c d)
    (h : u∈PiNat.cylinder v d) : branchMap a b u∈PiNat.cylinder (branchMap c b v) d :=
  pack_cyl ha (PiNat.self_mem_cylinder _ _) (delay_match h)
lemma root_match {u v : C} {d : ℕ} (h : u∈PiNat.cylinder v d) :
    rootMap u∈PiNat.cylinder (rootMap v) d :=
  pack_cyl h (PiNat.self_mem_cylinder _ _) (PiNat.self_mem_cylinder _ _)
lemma word_cont (b : ℕ) : Continuous (fun q : Arr×C=>pad (word q.1 q.2 b)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,z⟩
  have H := input_near x z b
  have E : (fun q : Arr×C=>pad (word q.1 q.2 b)) =ᶠ[𝓝 (x,z)] fun _=>pad (word x z b) := by
    filter_upwards [H] with q H
    rw [word_same_before le_rfl H.1 H.2]
  exact tendsto_const_nhds.congr' E.symm
lemma meet_union_small (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) (d : ℕ) (u : C) :
    meet (unionSet x xs zs) d u ↔
      meet (rootSet x) d u ∨ ∃ b<d, meet (optSet x xs zs b) d u := by
  constructor
  · rintro ⟨a,ha|ha,hu⟩
    · exact Or.inl ⟨a,ha,hu⟩
    obtain ⟨b,hb⟩ := mem_iUnion.mp ha
    by_cases hbd:b<d
    · exact Or.inr ⟨b,hbd,a,hb,hu⟩
    obtain ⟨v,hv,rfl⟩ := hb
    have hc := branch_cyl (u:=v) (le_of_not_gt hbd) (PiNat.self_mem_cylinder (pad (word x allTrue b)) d)
    exact Or.inl ⟨_,root_word_mem x b,fun i hi=>(hc i hi).symm.trans (hu i hi)⟩
  · rintro (⟨a,ha,hu⟩|⟨b,_,a,ha,hu⟩)
    · exact ⟨a,Or.inl ha,hu⟩
    · exact ⟨a,Or.inr (mem_iUnion.mpr ⟨b,ha⟩),hu⟩
theorem assemble_cont {Y : Type*} [TopologicalSpace Y] (x : Y→Arr)
    (xs : ℕ→Y→Arr) (zs : ℕ→Y→C)
    (hx : Continuous x) (hxs : ∀ b, Continuous (xs b)) (hzs : ∀ b,Continuous (zs b)) :
    Continuous (fun y=>assemble (x y) (fun b=>xs b y) (fun b=>zs b y)) := by
  have rootArg : Continuous (fun y : Y => (x y,allTrue)) := hx.prodMk continuous_const
  have rootC : Continuous (fun y=>gate (x y) allTrue) := by
    change Continuous ((fun q : Arr×C=>gate q.1 q.2) ∘ (fun y : Y=> (x y,allTrue)))
    exact gate_cont.comp rootArg
  have optC (b : ℕ) : Continuous (fun y=>gate (xs b y) (zs b y)) := by
    have arg : Continuous (fun y : Y => (xs b y,zs b y)) := (hxs b).prodMk (hzs b)
    change Continuous ((fun q : Arr×C=>gate q.1 q.2) ∘ (fun y : Y=>(xs b y,zs b y)))
    exact gate_cont.comp arg
  have baseC (b : ℕ) : Continuous (fun y=>pad (word (x y) allTrue b)) := by
    change Continuous ((fun q : Arr×C=>pad (word q.1 q.2 b)) ∘ (fun y : Y=>(x y,allTrue)))
    exact (word_cont b).comp rootArg
  apply prefix_cont
  intro y d
  have HR : ∀ᶠ v in 𝓝 y, ∀ u, meet (rootSet (x v)) d u ↔ meet (rootSet (x y)) d u := by
    filter_upwards [meet_eventually _ rootC y d] with v hv
    exact meet_map hv (fun _ _ h=>root_match h)
  have HO (b : ℕ) : ∀ᶠ v in 𝓝 y, ∀ u, meet (optSet (x v) (fun i=>xs i v) (fun i=>zs i v) b) d u ↔
      meet (optSet (x y) (fun i=>xs i y) (fun i=>zs i y) b) d u := by
    have Hbase : ∀ᶠ v in 𝓝 y, pad (word (x v) allTrue b) ∈ PiNat.cylinder (pad (word (x y) allTrue b)) d :=
      ((PiNat.isOpen_cylinder (fun _=>Bool) _ d).preimage (baseC b)).mem_nhds
        (PiNat.self_mem_cylinder _ _)
    filter_upwards [meet_eventually _ (optC b) y d,Hbase] with v hv hb
    exact meet_map hv (fun _ _ h=>branch_match hb h)
  have Hfin : ∀ᶠ v in 𝓝 y, ∀ b∈Finset.range d, ∀ u,
      meet (optSet (x v) (fun i=>xs i v) (fun i=>zs i v) b) d u ↔
      meet (optSet (x y) (fun i=>xs i y) (fun i=>zs i y) b) d u := by
    rw [Finset.eventually_all]
    exact fun b _=> HO b
  filter_upwards [HR,Hfin] with v hv hb
  intro u
  rw [assemble_coe,assemble_coe,meet_union_small,meet_union_small,hv u]
  apply or_congr_right
  constructor
  · rintro ⟨b,hd,hu⟩
    exact ⟨b,hd,(hb b (Finset.mem_range.mpr hd) u).mp hu⟩
  · rintro ⟨b,hd,hu⟩
    exact ⟨b,hd,(hb b (Finset.mem_range.mpr hd) u).mpr hu⟩
end
end RationalSeq
