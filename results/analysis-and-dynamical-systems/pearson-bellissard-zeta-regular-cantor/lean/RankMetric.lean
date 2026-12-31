import RankMatch
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Hausdorff
open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

def vnode (y : Ray) (n : ℕ) : Vertex := ⟨node y n,node_pos y n⟩
theorem vnode_child (y : Ray) (n : ℕ) : vnode y (n+1)=child (vnode y n) (y n) := rfl
theorem rank_node_strict (x : ℕ→Ray) (y : Ray) : StrictMono (fun n=>rank x (vnode y n)) :=
  strictMono_nat_of_lt_succ fun n=>by rw [vnode_child]; exact rank_child_lt x _ _
theorem rank_node_ge (x : ℕ→Ray) (y : Ray) (n : ℕ) : n+1≤rank x (vnode y n) := by
  induction n with
  | zero => exact rank_pos x _
  | succ n ih =>
    have h : rank x (vnode y n)<rank x (vnode y (n+1)) := rank_node_strict x y (Nat.lt_succ_self n)
    omega

theorem bit_injective : Injective bit := by intro a b; cases a <;> cases b <;> simp [bit]
theorem node_eq_iff (y z : Ray) (n : ℕ) : node y n=node z n ↔ ∀ i<n,y i=z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h i hi
      have hp := congrArg (· / 2) h; rw [node_parent,node_parent] at hp
      by_cases he : i<n
      · exact ih.mp hp i he
      · have hij : i=n := by omega
        subst i
        rw [node_succ,node_succ,hp] at h
        exact bit_injective (by omega)
    · intro h
      rw [node_succ,node_succ,ih.mpr (fun i hi=>h i (by omega)),h n (by omega)]
theorem node_eq_of_prefix {y z : Ray} {n : ℕ} (h : z∈PiNat.cylinder y n) : vnode z n=vnode y n :=
  Subtype.ext ((node_eq_iff z y n).mpr h)
theorem node_level_unique {y z : Ray} {n m : ℕ} (h : node y n=node z m) : n=m := by
  rcases lt_trichotomy n m with hn|rfl|hm
  · have hh := (node_upper y n).trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤m by omega)).trans (node_lower z m))
    omega
  · rfl
  · have hh := (node_upper z m).trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤n by omega)).trans (node_lower y n))
    omega

theorem cylinder_node_eq (y : Ray) (n : ℕ) : Cylinder (node y n)=PiNat.cylinder y n := by
  ext z; constructor
  · rintro ⟨m,hm⟩
    have hmn := node_level_unique hm
    subst m
    exact (node_eq_iff z y n).mp hm
  · intro hz; exact ⟨n,(node_eq_iff z y n).mpr hz⟩
theorem all_vertices_realized (v : ℕ) (hv : 0<v) : ∃ y : Ray,∃ n,node y n=v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases h1 : v=1
    · exact ⟨fun _=>false,0,by simp [h1]⟩
    have hp : 0<v/2 := by omega
    obtain ⟨y,n,hy⟩:=ih (v/2) (by omega) hp
    let b : Bool := if v%2=1 then true else false
    let z := Function.update y n b
    have hpref : z∈PiNat.cylinder y n := PiNat.update_mem_cylinder y n b
    have hnode : node z n=node y n := (node_eq_iff z y n).mpr hpref
    refine ⟨z,n+1,?_⟩
    rw [node_succ,hnode,hy]
    have hz : z n=b := by simp [z]
    have hb : bit b=v%2 := by
      unfold b
      by_cases h : v%2=1
      · simp [bit,h]
      · have hh : v%2=0 := by omega
        simp [bit,h,hh]
    rw [hz,hb]; omega
theorem cylinder_repr (v : Vertex) : ∃ (y : Ray) (n : ℕ),Cylinder v.val=PiNat.cylinder y n ∧ vnode y n=v := by
  obtain ⟨y,n,h⟩:=all_vertices_realized v.val v.property
  exact ⟨y,n,by rw [←h,cylinder_node_eq],Subtype.ext h⟩
theorem cylinder_isOpen (v : Vertex) : IsOpen (Cylinder v.val) := by
  obtain ⟨y,n,h,_⟩:=cylinder_repr v
  rw [h]; exact PiNat.isOpen_cylinder (fun _=>Bool) y n

def weight (x : ℕ→Ray) (s : ℝ) (v : Vertex) : ℝ := ((rank x v:ℕ):ℝ)^(-(1/s))
theorem weight_pos (x : ℕ→Ray) (s : ℝ) (v : Vertex) : 0<weight x s v :=
  Real.rpow_pos_of_pos (by exact_mod_cast rank_pos x v) _
theorem weight_lt_of_rank_lt (x : ℕ→Ray) {s : ℝ} (hs : 0<s) {v w : Vertex} (h : rank x v<rank x w) :
    weight x s w<weight x s v := by
  exact Real.rpow_lt_rpow_of_neg (by exact_mod_cast rank_pos x v) (by exact_mod_cast h) (neg_neg_of_pos (one_div_pos.mpr hs))
theorem weight_node_strictAnti (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (y : Ray) :
    StrictAnti (fun n=>weight x s (vnode y n)) := fun i j h=>weight_lt_of_rank_lt x hs (rank_node_strict x y h)
theorem weight_node_tendsto_zero (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (y : Ray) :
    Tendsto (fun n=>weight x s (vnode y n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n=>rank x (vnode y n)) atTop atTop :=
    tendsto_atTop_mono (fun n=>(Nat.le_succ n).trans (rank_node_ge x y n)) tendsto_id
  exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop.comp h)

def δ (x : ℕ→Ray) (s : ℝ) (y z : Ray) : ℝ := by
  classical
  exact if y=z then 0 else weight x s (vnode y (PiNat.firstDiff y z))
theorem δ_self (x : ℕ→Ray) (s : ℝ) (y : Ray) : δ x s y y=0 := by simp [δ]
theorem δ_ne (x : ℕ→Ray) (s : ℝ) {y z : Ray} (h : y≠z) :
    δ x s y z=weight x s (vnode y (PiNat.firstDiff y z)) := by simp [δ,h]
theorem δ_nonneg (x : ℕ→Ray) (s : ℝ) (y z : Ray) : 0≤δ x s y z := by
  by_cases h : y=z
  · subst z; simp [δ_self]
  · rw [δ_ne x s h]; exact (weight_pos x s _).le
theorem δ_comm (x : ℕ→Ray) (s : ℝ) (y z : Ray) : δ x s y z=δ x s z y := by
  by_cases h : y=z
  · subst z; rfl
  · rw [δ_ne x s h,δ_ne x s (Ne.symm h),←PiNat.firstDiff_comm y z]
    congr 1
    exact node_eq_of_prefix (PiNat.mem_cylinder_firstDiff y z)
theorem δ_eq_zero (x : ℕ→Ray) (s : ℝ) (y z : Ray) (h : δ x s y z=0) : y=z := by
  by_contra hn
  rw [δ_ne x s hn] at h
  exact (weight_pos x s _).ne' h
theorem δ_ultra (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (a b c : Ray) :
    δ x s a c≤max (δ x s a b) (δ x s b c) := by
  by_cases hab : a=b
  · subst b; exact le_max_right _ _
  by_cases hbc : b=c
  · subst c; exact le_max_left _ _
  by_cases hac : a=c
  · subst c; rw [δ_self]; exact (δ_nonneg x s a b).trans (le_max_left _ _)
  rw [δ_ne x s hac,δ_ne x s hab,δ_ne x s hbc]
  have hmin := PiNat.min_firstDiff_le a b c hac
  rcases le_total (PiNat.firstDiff a b) (PiNat.firstDiff b c) with h|h
  · rw [min_eq_left h] at hmin
    exact ((weight_node_strictAnti x hs a).antitone hmin).trans (le_max_left _ _)
  · rw [min_eq_right h] at hmin
    have hpre : b∈PiNat.cylinder a (PiNat.firstDiff b c) := by
      intro i hi
      exact (PiNat.apply_eq_of_lt_firstDiff (hi.trans_le h) : a i=b i).symm
    rw [node_eq_of_prefix hpre]
    exact ((weight_node_strictAnti x hs a).antitone hmin).trans (le_max_right _ _)
theorem δ_triangle (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (a b c : Ray) :
    δ x s a c≤δ x s a b+δ x s b c :=
  (δ_ultra x hs a b c).trans (max_le (le_add_of_nonneg_right (δ_nonneg x s b c)) (le_add_of_nonneg_left (δ_nonneg x s a b)))

theorem δ_le_weight_iff (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (y z : Ray) (n : ℕ) :
    δ x s y z≤weight x s (vnode y n) ↔ z∈PiNat.cylinder y n := by
  by_cases hyz : y=z
  · subst z; rw [δ_self]; exact iff_of_true (weight_pos x s _).le (PiNat.self_mem_cylinder _ _)
  rw [δ_ne x s hyz,PiNat.mem_cylinder_comm y z n,PiNat.mem_cylinder_iff_le_firstDiff hyz]
  exact (weight_node_strictAnti x hs y).le_iff_ge
theorem isOpen_iff_δ (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (U : Set Ray) :
    IsOpen U ↔ ∀ y∈U,∃ ε>0,∀ z,δ x s y z<ε→z∈U := by
  constructor
  · intro hU y hy
    obtain ⟨V,⟨z,n,rfl⟩,hy',hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _=>Bool)).exists_subset_of_mem_open hy hU
    rw [←PiNat.mem_cylinder_iff_eq.mp hy'] at hsub
    exact ⟨_,weight_pos x s _,fun w hw=>hsub ((δ_le_weight_iff x hs y w n).mp hw.le)⟩
  · intro h
    apply (PiNat.isTopologicalBasis_cylinders (fun _=>Bool)).isOpen_iff.mpr
    intro y hy
    obtain ⟨ε,hε,hyn⟩:=h y hy
    obtain ⟨n,hn⟩:= (eventually_atTop.mp ((weight_node_tendsto_zero x hs y).eventually (gt_mem_nhds hε)))
    exact ⟨PiNat.cylinder y n,⟨y,n,rfl⟩,PiNat.self_mem_cylinder _ _,fun z hz=>hyn z (((δ_le_weight_iff x hs y z n).mpr hz).trans_lt (hn n le_rfl))⟩

-- The induced topology is definitionally the old product topology.
@[instance_reducible] def rankMetric (x : ℕ→Ray) {s : ℝ} (hs : 0<s) : MetricSpace Ray :=
  MetricSpace.ofDistTopology (δ x s) (δ_self x s) (δ_comm x s) (δ_triangle x hs) (isOpen_iff_δ x hs) (δ_eq_zero x s)

theorem cylinder_closedBall (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (y : Ray) (n : ℕ) :
    letI := rankMetric x hs
    Cylinder (node y n)=Metric.closedBall y (weight x s (vnode y n)) := by
  letI := rankMetric x hs
  rw [cylinder_node_eq]
  ext z
  change z∈PiNat.cylinder y n ↔ δ x s z y≤weight x s (vnode y n)
  rw [δ_comm x s z y]
  exact (δ_le_weight_iff x hs y z n).symm

-- Exact diameter is attained by choosing the two distinct next bits.
theorem cylinder_diameter (x : ℕ→Ray) {s : ℝ} (hs : 0<s) (v : Vertex) :
    letI := rankMetric x hs
    Metric.ediam (Cylinder v.val)=ENNReal.ofReal (weight x s v) := by
  letI := rankMetric x hs
  obtain ⟨y,n,hv,hvn⟩:=cylinder_repr v
  rw [hv,←hvn]
  have hup : Metric.ediam (PiNat.cylinder y n)≤ENNReal.ofReal (weight x s (vnode y n)) := by
    apply Metric.ediam_le
    intro a ha b hb
    rw [edist_dist]
    change ENNReal.ofReal (δ x s a b)≤_
    have h1 := (δ_le_weight_iff x hs y a n).mpr ha
    have h2 := (δ_le_weight_iff x hs y b n).mpr hb
    exact ENNReal.ofReal_le_ofReal ((δ_ultra x hs a y b).trans (max_le (by simpa only [δ_comm x s a y] using h1) h2))
  refine le_antisymm hup ?_
  let a := Function.update y n false
  let b := Function.update y n true
  have ha : a∈PiNat.cylinder y n := PiNat.update_mem_cylinder y n false
  have hb : b∈PiNat.cylinder y n := PiNat.update_mem_cylinder y n true
  have hab : a≠b := by intro h; have hh:=congrFun h n; simp [a,b] at hh
  have hf : PiNat.firstDiff a b=n := by
    apply le_antisymm
    · by_contra! h
      have hh := PiNat.apply_eq_of_lt_firstDiff h
      change a n=b n at hh; simp [a,b] at hh
    · exact (PiNat.mem_cylinder_iff_le_firstDiff hab n).mp (fun i hi=> (ha i hi).trans (hb i hi).symm)
  have he := Metric.edist_le_ediam_of_mem ha hb
  rw [edist_dist] at he
  change ENNReal.ofReal (δ x s a b)≤_ at he
  rw [δ_ne x s hab,hf,node_eq_of_prefix ha] at he
  exact he

#print axioms rankMetric
#print axioms δ_ultra
#print axioms cylinder_diameter
end
end PB
