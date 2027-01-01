import Tree
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Perfect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace LowerAssouad
open Set
noncomputable section

def scale (k : ℕ) : ℝ := (1/5:ℝ)^k
@[simp] theorem scale_zero : scale 0=1 := by simp [scale]
theorem scale_succ (k : ℕ) : scale (k+1)=scale k/5 := by simp [scale,pow_succ,div_eq_mul_inv]
theorem scale_pos (k : ℕ) : 0<scale k := by unfold scale; positivity
theorem scale_le_one (k : ℕ) : scale k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem scale_mono {j k : ℕ} (h : j≤k) : scale k≤scale j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem scale_lt {j k : ℕ} (h : j<k) : scale k<scale j :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
theorem scale_add (j k : ℕ) : scale (j+k)=scale j*scale k := by simp [scale,pow_add]
theorem scale_small {ε : ℝ} (hε : 0<ε) : ∃ k, scale k<ε :=
  exists_pow_lt_of_lt_one hε (by norm_num)
theorem scale_nonzero (k : ℕ) : scale k≠0 := ne_of_gt (scale_pos k)

/-- Left endpoint in the base-five coding 0,2,4. -/
def lo : Word → ℝ
  | [] => 0
  | a::v => (2*(a.val:ℝ)+lo v)/5

def interval (v : Word) : Set ℝ := Icc (lo v) (lo v+scale v.length)

theorem lo_nonneg (v : Word) : 0≤lo v := by
  induction v with
  | nil => simp [lo]
  | cons a v ih => simp only [lo]; positivity

theorem hi_le_one (v : Word) : lo v+scale v.length≤1 := by
  induction v with
  | nil => norm_num [lo]
  | cons a v ih =>
    have ha : (a.val:ℝ)≤2 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    simp only [lo,List.length_cons,scale_succ]
    linarith

theorem interval_subset_unit (v : Word) : interval v ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  exact ⟨(lo_nonneg v).trans hx.1,hx.2.trans (hi_le_one v)⟩

theorem interval_lo (v : Word) : lo v ∈ interval v :=
  ⟨le_rfl,by have h := scale_pos v.length; linarith⟩

theorem lo_append (v w : Word) : lo (v++w)=lo v+scale v.length*lo w := by
  induction v with
  | nil => simp [lo]
  | cons a v ih =>
    simp only [List.cons_append,lo,ih,List.length_cons,scale_succ]
    ring

theorem interval_affine (v w : Word) (x : ℝ) :
    x ∈ interval (v++w) ↔
      lo w≤(x-lo v)/scale v.length ∧ (x-lo v)/scale v.length≤lo w+scale w.length := by
  unfold interval
  simp only [mem_Icc,lo_append,List.length_append,scale_add]
  rw [le_div_iff₀ (scale_pos _),div_le_iff₀ (scale_pos _)]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> nlinarith

theorem interval_nested (v w : Word) : interval (v++w)⊆interval v := by
  intro x hx
  have hx1 := hx.1
  have hx2 := hx.2
  change lo (v++w)≤x at hx1
  change x≤lo (v++w)+scale (v++w).length at hx2
  rw [lo_append] at hx1 hx2
  rw [List.length_append,scale_add] at hx2
  have hp := scale_pos v.length
  have h1 := mul_nonneg hp.le (lo_nonneg w)
  have h2 := mul_le_mul_of_nonneg_left (hi_le_one w) hp.le
  constructor <;> linarith

theorem interval_cons_mem (a : Digit) (v : Word) (x : ℝ) :
    x∈interval (a::v) ↔ 5*x-2*(a.val:ℝ)∈interval v := by
  unfold interval
  simp only [mem_Icc,lo,List.length_cons,scale_succ]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem interval_diameter {v : Word} {x y : ℝ}
    (hx : x∈interval v) (hy : y∈interval v) :
    |x-y|≤scale v.length := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem interval_sep {v w : Word} (hlen : v.length=w.length) (hne : v≠w)
    {x y : ℝ} (hx : x∈interval v) (hy : y∈interval w) :
    scale v.length≤|x-y| := by
  induction v generalizing w x y with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      have hlen' : v.length=w.length := by simpa using hlen
      have hx' := (interval_cons_mem a v x).mp hx
      have hy' := (interval_cons_mem b w y).mp hy
      by_cases hab : a=b
      · subst b
        have hvw : v≠w := by intro h; subst w; contradiction
        have H := ih hlen' hvw hx' hy'
        have he : (5*x-2*(a.val:ℝ))-(5*y-2*(a.val:ℝ))=5*(x-y) := by ring
        rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5)] at H
        rw [List.length_cons,scale_succ]
        linarith
      · have hxU := interval_subset_unit v hx'
        have hyU := interval_subset_unit w hy'
        have hd : a.val≠b.val := fun h => hab (Fin.ext h)
        have hs : scale (a::v).length≤(1/5:ℝ) := by
          rw [List.length_cons,scale_succ]
          have := scale_le_one v.length
          linarith
        rcases lt_or_gt_of_ne hd with hl|hl
        · have hd' : (a.val:ℝ)+1≤b.val := by exact_mod_cast Nat.succ_le_of_lt hl
          have hxy : (1/5:ℝ)≤y-x := by linarith [hxU.2,hyU.1]
          have hneg : x-y≤0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
        · have hd' : (b.val:ℝ)+1≤a.val := by exact_mod_cast Nat.succ_le_of_lt hl
          have hxy : (1/5:ℝ)≤x-y := by linarith [hxU.1,hyU.2]
          have hpos : 0≤x-y := by linarith
          rw [abs_of_nonneg hpos]
          linarith

theorem zeros_lo (n : ℕ) : lo (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lo,List.replicate_succ,ih]

def levelSet (k : ℕ) : Set ℝ := ⋃ v ∈ desc root k, interval v

def F : Set ℝ := ⋂ k : ℕ, levelSet k

theorem F_level {x : ℝ} (hx : x∈F) (k : ℕ) : ∃ v ∈ desc root k, x∈interval v := by
  have h := Set.mem_iInter.mp hx k
  simpa [levelSet] using h

theorem F_subset_unit : F⊆Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨v,hv,hxv⟩ := F_level hx 0
  exact interval_subset_unit v hxv

theorem F_closed : IsClosed F := by
  apply isClosed_iInter
  intro k
  apply isClosed_biUnion_finset
  intro v hv
  exact isClosed_Icc

theorem F_compact : IsCompact F := isCompact_Icc.of_isClosed_subset F_closed F_subset_unit

theorem valid_take {s : State} {v : Word} (hv : valid s v) (k : ℕ) : valid s (v.take k) := by
  have h := (valid_append s (v.take k) (v.drop k)).mp (by simpa using hv)
  exact h.1

theorem lo_mem_F {v : Word} (hv : valid root v) : lo v∈F := by
  apply Set.mem_iInter.mpr
  intro k
  apply Set.mem_iUnion.mpr
  by_cases hk : k≤v.length
  · refine ⟨v.take k,Set.mem_iUnion.mpr ⟨mem_desc.mpr ⟨by simp [List.length_take,hk],valid_take hv k⟩,?_⟩⟩
    exact interval_nested (v.take k) (v.drop k) (by simpa using interval_lo v)
  · let w := v++List.replicate (k-v.length) 0
    have hw : w.length=k := by simp [w]; omega
    have hw' : valid root w := (valid_append root v _).mpr ⟨hv,zeros_valid _ _⟩
    refine ⟨w,Set.mem_iUnion.mpr ⟨mem_desc.mpr ⟨hw,hw'⟩,?_⟩⟩
    have hh : lo w=lo v := by simp [w,lo_append,zeros_lo]
    rw [←hh]
    exact interval_lo w

theorem F_nonempty : F.Nonempty := ⟨0,lo_mem_F (v:=[]) (by trivial)⟩

/-- Cylinder embedded as a subset of the actual metric subspace F. -/
def cyl (v : Word) : Set F := {x | (x:ℝ)∈interval v}

theorem cyl_nonempty {v : Word} (hv : valid root v) : (cyl v).Nonempty :=
  ⟨⟨lo v,lo_mem_F hv⟩,interval_lo v⟩

theorem cyl_closed (v : Word) : IsClosed (cyl v) :=
  isClosed_Icc.preimage continuous_subtype_val

theorem cyl_nested (v w : Word) : cyl (v++w)⊆cyl v :=
  fun _ hx => interval_nested v w hx

theorem cyl_diam {v : Word} {x y : F} (hx : x∈cyl v) (hy : y∈cyl v) :
    dist x y≤scale v.length := by
  change |(x:ℝ)-(y:ℝ)|≤_
  exact interval_diameter hx hy

theorem cyl_sep {v w : Word} (hlen : v.length=w.length) (hne : v≠w)
    {x y : F} (hx : x∈cyl v) (hy : y∈cyl w) :
    scale v.length≤dist x y := by
  change _≤|(x:ℝ)-(y:ℝ)|
  exact interval_sep hlen hne hx hy

theorem cyl_sep_outside {v : Word} {x y : F} (hx : x∈cyl v) (hy : y∉cyl v) :
    scale v.length≤dist x y := by
  obtain ⟨w,hw,hyw⟩ := F_level y.property v.length
  have hlen := (mem_desc.mp hw).1
  have hne : v≠w := by intro h; subst w; exact hy hyw
  exact cyl_sep hlen.symm hne hx hyw

theorem cyl_inside_ball {v : Word} {x : F} (hx : x∈cyl v) :
    cyl v⊆Metric.closedBall x (scale v.length) :=
  fun y hy => Metric.mem_closedBall.mpr (cyl_diam hy hx)

theorem ball_inside_cyl {v : Word} {x : F} (hx : x∈cyl v) :
    Metric.closedBall x (scale v.length/2)⊆cyl v := by
  intro y hy
  by_contra h
  have H := cyl_sep_outside hx h
  have hy' := Metric.mem_closedBall.mp hy
  rw [dist_comm] at hy'
  have := scale_pos v.length
  linarith

theorem cyl_partition {v : Word} (hv : valid root v) (L : ℕ) :
    cyl v = ⋃ w ∈ desc (walk root v) L, cyl (v++w) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,hxu⟩ := F_level x.property (v.length+L)
    have hul := (mem_desc.mp hu).1
    have huv : u.take v.length = v := by
      by_contra hn
      have hlen : (u.take v.length).length=v.length := by simp [List.length_take,hul]
      have hxt : x∈cyl (u.take v.length) := by
        exact interval_nested (u.take v.length) (u.drop v.length) (by simpa using hxu)
      have H := cyl_sep hlen hn hxt hx
      rw [dist_self,hlen] at H
      exact (not_lt_of_ge H (scale_pos _)).elim
    let w := u.drop v.length
    have huw : v++w=u := by rw [←huv]; exact List.take_append_drop _ _
    have hvl : w.length=L := by simp [w,hul]
    have hvw := (valid_append root v w).mp (by rw [huw]; exact (mem_desc.mp hu).2)
    refine Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨mem_desc.mpr ⟨hvl,hvw.2⟩,?_⟩⟩
    rw [huw]
    exact hxu
  · intro hx
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hmem,hxw⟩ := Set.mem_iUnion.mp hw
    exact cyl_nested v w hxw

theorem cyl_child_distinct {v : Word} (hv : valid root v) :
    ∃ x y : F, x∈cyl (v++[0]) ∧ y∈cyl (v++[1]) ∧ x≠y := by
  have h0 : valid root (v++[0]) := (valid_append root v _).mpr ⟨hv,by simp [valid,zero_mem]⟩
  have h1 : valid root (v++[1]) := (valid_append root v _).mpr ⟨hv,by simp [valid,one_mem]⟩
  obtain ⟨x,hx⟩ := cyl_nonempty h0
  obtain ⟨y,hy⟩ := cyl_nonempty h1
  refine ⟨x,y,hx,hy,?_⟩
  intro he
  have H := cyl_sep (by simp : (v++[0]).length=(v++[1]).length) (by simp) hx hy
  rw [he,dist_self] at H
  exact (not_lt_of_ge H (scale_pos _)).elim

theorem F_no_isolated {x : ℝ} (hx : x∈F) {ε : ℝ} (hε : 0<ε) :
    ∃ y∈F, y≠x ∧ dist x y<ε := by
  obtain ⟨k,hk⟩ := scale_small hε
  obtain ⟨v,hv,hxv⟩ := F_level hx k
  obtain ⟨a,b,ha,hb,hab⟩ := cyl_child_distinct (mem_desc.mp hv).2
  let xx : F := ⟨x,hx⟩
  have hlen := (mem_desc.mp hv).1
  have hA : dist xx a<ε := (cyl_diam hxv (cyl_nested v [0] ha)).trans_lt (by simpa [hlen] using hk)
  have hB : dist xx b<ε := (cyl_diam hxv (cyl_nested v [1] hb)).trans_lt (by simpa [hlen] using hk)
  by_cases h : a=xx
  · exact ⟨b,b.property,fun e => hab (h.trans (Subtype.ext e.symm)),hB⟩
  · exact ⟨a,a.property,fun e => h (Subtype.ext e),hA⟩

theorem F_perfect : Perfect F := by
  refine ⟨F_closed,preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y,hy,hyne,hxy⟩ := F_no_isolated hx hε
  exact ⟨y,⟨hεU (Metric.mem_ball.mpr (by simpa [dist_comm] using hxy)),hy⟩,hyne⟩

theorem F_diam_lower : (2/5:ℝ)≤Metric.diam F := by
  have h0 : (0:ℝ)∈F := lo_mem_F (v:=[]) (by trivial)
  have h1 : (2/5:ℝ)∈F := by
    have H := lo_mem_F (v:=[1]) (by simp [valid,root,children])
    simpa [lo] using H
  have h := Metric.dist_le_diam_of_mem F_compact.isBounded h0 h1
  norm_num [Real.dist_eq] at h
  exact h

theorem F_diam_upper : Metric.diam F≤1 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  have Hx := F_subset_unit hx
  have Hy := F_subset_unit hy
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [Hx.1,Hx.2,Hy.1,Hy.2]

#print axioms F_compact
#print axioms F_perfect
#print axioms interval_sep
#print axioms cyl_partition
#print axioms F_no_isolated
end
end LowerAssouad
