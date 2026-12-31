import Exact
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval BigOperators
namespace KDC

-- Tagged subdivision, with arbitrary positive number of intervals.
structure Partition (P : Data) where
  n : ℕ
  hn : 0<n
  p : ℕ→ℝ
  strict : StrictMonoOn p (Icc 0 n)
  first : p 0=P.a
  last : p n=P.b
  tag : Fin n→ℝ
  tag_mem : ∀ i,tag i∈Icc (p i.val) (p (i.val+1))

namespace Partition

theorem node_mono {P : Data} (Q : Partition P) {i j : ℕ} (hij : i≤j) (hj : j≤Q.n) :
    Q.p i≤Q.p j := Q.strict.monotoneOn ⟨Nat.zero_le _,hij.trans hj⟩ ⟨Nat.zero_le _,hj⟩ hij

theorem node_mem {P : Data} (Q : Partition P) {i : ℕ} (hi : i≤Q.n) :
    Q.p i∈I P := by
  refine ⟨?_,?_⟩
  · rw [←Q.first]; exact Q.node_mono (Nat.zero_le _) hi
  · rw [←Q.last]; exact Q.node_mono hi le_rfl

theorem node_gt_a {P : Data} (Q : Partition P) {i : ℕ} (hi : 0 < i) (hin : i ≤ Q.n) :
    P.a<Q.p i := by
  rw [←Q.first]
  exact Q.strict ⟨le_rfl,Q.hn.le⟩ ⟨Nat.zero_le _,hin⟩ hi

theorem tag_in_I {P : Data} (Q : Partition P) (i : Fin Q.n) : Q.tag i∈I P :=
  ⟨(Q.node_mem i.isLt.le).1.trans (Q.tag_mem i).1,
    (Q.tag_mem i).2.trans (Q.node_mem i.isLt).2⟩

noncomputable def cell {P : Data} (Q : Partition P) (i : Fin Q.n) : Set ℝ :=
    if i.val=0 then Icc P.a (Q.p 1) else Ioc (Q.p i.val) (Q.p (i.val+1))

theorem cell_measurable {P : Data} (Q : Partition P) (i : Fin Q.n) : MeasurableSet (Q.cell i) := by
  unfold cell
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

theorem cell_in_interval {P : Data} (Q : Partition P) (i : Fin Q.n) {x : ℝ} (hx : x∈Q.cell i) :
    x∈Icc (Q.p i.val) (Q.p (i.val+1)) := by
  unfold cell at hx
  split at hx
  · rename_i h
    simpa [h,Q.first] using hx
  · exact ⟨hx.1.le,hx.2⟩

theorem cell_strict_left {P : Data} (Q : Partition P) (i : Fin Q.n) (hi : i.val≠0)
    {x : ℝ} (hx : x∈Q.cell i) : Q.p i.val<x := by
  unfold cell at hx
  rw [if_neg hi] at hx
  exact hx.1

theorem cell_disjoint {P : Data} (Q : Partition P) {i j : Fin Q.n} (hne : i≠j) {x : ℝ}
    (hi : x∈Q.cell i) (hj : x∈Q.cell j) : False := by
  have hh (i j : Fin Q.n) (hlt : i.val<j.val) (hi : x∈Q.cell i) (hj : x∈Q.cell j) : False := by
    have hu := (Q.cell_in_interval i hi).2
    have hl := Q.cell_strict_left j (by omega) hj
    have hm := Q.node_mono hlt j.isLt.le
    exact (not_lt_of_ge (hu.trans hm)) hl
  have hne' : i.val≠j.val := fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with h|h
  · exact hh i j h hi hj
  · exact hh j i h hj hi

theorem cover {P : Data} (Q : Partition P) {x : ℝ} (hx : x∈I P) :
    ∃ i : Fin Q.n,x∈Q.cell i := by
  classical
  let prop : ℕ→Prop := fun k=>1≤k ∧ k≤Q.n ∧ x≤Q.p k
  have h : ∃ k,prop k := ⟨Q.n,Q.hn,le_rfl,Q.last ▸ hx.2⟩
  let k := Nat.find h
  have hk : prop k := Nat.find_spec h
  let i : Fin Q.n := ⟨k-1,by omega⟩
  have hi : i.val+1=k := by exact Nat.sub_add_cancel hk.1
  refine ⟨i,?_⟩
  unfold cell
  by_cases h0 : i.val=0
  · rw [if_pos h0]
    refine ⟨hx.1,?_⟩
    have hk1 : k=1 := by omega
    simpa [hk1] using hk.2.2
  · rw [if_neg h0]
    refine ⟨?_,?_⟩
    · by_contra! hle
      have hh : prop i.val := ⟨by omega, i.isLt.le,hle⟩
      exact Nat.find_min h (show i.val<Nat.find h by change i.val<k; omega) hh
    · simpa [hi] using hk.2.2

theorem cell_mass {P : Data} (Q : Partition P) (i : Fin Q.n) :
    P.ν.real (Q.cell i)=cumulative P (Q.p (i.val+1))-cumulative P (Q.p i.val) := by
  have hu : P.a<Q.p (i.val+1) := Q.node_gt_a (Nat.zero_lt_succ i.val) i.isLt
  unfold cell
  by_cases h0 : i.val=0
  · rw [if_pos h0,h0,Q.first,cumulative_a,sub_zero,cumulative,if_neg (not_le_of_gt (Q.node_gt_a Nat.zero_lt_one Q.hn))]
    have he : P.ν (Icc P.a (Q.p 1))=P.ν (Iic (Q.p 1)) := by
      apply measure_congr
      filter_upwards [I_carried P] with t ht
      apply propext
      change P.a≤t ∧ t≤Q.p 1 ↔ t≤Q.p 1
      simp [ht.1]
    unfold Measure.real
    rw [he]
  · rw [if_neg h0,cumulative,if_neg (not_le_of_gt hu),cumulative,
      if_neg (not_le_of_gt (Q.node_gt_a (Nat.pos_of_ne_zero h0) i.isLt.le))]
    have he : Ioc (Q.p i.val) (Q.p (i.val+1)) = Iic (Q.p (i.val+1)) \ Iic (Q.p i.val) := by
      ext t
      simp [and_comm]
    rw [he,measureReal_sdiff (Iic_subset_Iic.mpr (Q.node_mono (Nat.le_succ _) i.isLt)) measurableSet_Iic]

noncomputable def taggedSum {P : Data} (Q : Partition P) (f : ℝ→ℝ) : ℝ :=
  ∑ i : Fin Q.n, f (Q.tag i)*(cumulative P (Q.p (i.val+1))-cumulative P (Q.p i.val))

noncomputable def step {P : Data} (Q : Partition P) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin Q.n,(Q.cell i).indicator (fun _=>f (Q.tag i)) x

theorem step_eq {P : Data} (Q : Partition P) (f : ℝ→ℝ) {i : Fin Q.n} {x : ℝ}
    (hx : x∈Q.cell i) : Q.step f x=f (Q.tag i) := by
  classical
  unfold step
  rw [Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hj
    have hn : x∉Q.cell j := fun hjx=>Q.cell_disjoint hj hjx hx
    simp [hn]
  · simp

theorem step_integrable {P : Data} (Q : Partition P) (f : ℝ→ℝ) :
    Integrable (Q.step f) P.ν := by
  unfold step
  exact integrable_finsetSum Finset.univ fun i _=>(integrable_const _).indicator (Q.cell_measurable i)

theorem step_integral {P : Data} (Q : Partition P) (f : ℝ→ℝ) :
    (∫ x,Q.step f x ∂P.ν)=Q.taggedSum f := by
  unfold step taggedSum
  rw [integral_finsetSum Finset.univ (fun i _=>(integrable_const _).indicator (Q.cell_measurable i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (Q.cell_measurable i),smul_eq_mul]
  change P.ν.real (Q.cell i)*f (Q.tag i)=_
  rw [Q.cell_mass]
  ring

theorem abs_dist_tag {P : Data} (Q : Partition P) (i : Fin Q.n) {x : ℝ} (hx : x∈Q.cell i) :
    |x-Q.tag i|≤Q.p (i.val+1)-Q.p i.val := by
  have h := Q.cell_in_interval i hx
  have h' := Q.tag_mem i
  exact abs_le.mpr ⟨by linarith [h.1,h'.2],by linarith [h.2,h'.1]⟩

end Partition

-- This is the actual tagged Riemann–Stieltjes mesh-limit definition.
def HasRSIntegral (P : Data) (f : ℝ→ℝ) (v : ℝ) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ Q : Partition P,
    (∀ i : Fin Q.n,Q.p (i.val+1)-Q.p i.val<δ) → |Q.taggedSum f-v|<ε

theorem cumulative_RiemannStieltjes (P : Data) {f : ℝ→ℝ} (hf : ContinuousOn f (I P)) :
    HasRSIntegral P f (∫ t,f t ∂P.ν) := by
  intro ε hε
  have hsmall : 0<ε/(2*M P) := div_pos hε (by linarith [M_pos P])
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((I_compact P).uniformContinuousOn_of_continuous hf) _ hsmall
  refine ⟨δ,hδ,?_⟩
  intro Q hmesh
  have hi : Integrable f P.ν := carried_continuous_integrable P.hab.le (I_carried P) hf
  have hb : ∀ᵐ t∂P.ν, ‖Q.step f t-f t‖≤ε/(2*M P) := by
    filter_upwards [I_carried P] with t ht
    obtain ⟨i,hi⟩ := Q.cover ht
    rw [Q.step_eq f hi,Real.norm_eq_abs]
    have hdist : dist (Q.tag i) t<δ := by
      rw [dist_comm,Real.dist_eq]
      exact (Q.abs_dist_tag i hi).trans_lt (hmesh i)
    exact (by simpa [Real.dist_eq] using (hu _ (Q.tag_in_I i) _ ht hdist).le)
  rw [← Q.step_integral,← integral_sub (Q.step_integrable f) hi,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const hb
  have he : ε/(2*M P)*P.ν.real univ=ε/2 := by
    change ε/(2*M P)*M P=ε/2
    field_simp [ne_of_gt (M_pos P)]
  rw [he] at h
  exact h.trans_lt (by linarith)

theorem source_RS_f (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    HasRSIntegral P f (∫ t,f t ∂P.ν) :=
  cumulative_RiemannStieltjes P hf.2.1.continuousOn

theorem source_RS_tangent (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    HasRSIntegral P (fun t=>(t-mid P)*derivWithin f (I P) t) (U P f) :=
  cumulative_RiemannStieltjes P ((continuous_id.sub continuous_const).continuousOn.mul
    (derivWithin_continuousOn P f hf))

#print axioms cumulative_RiemannStieltjes
#print axioms source_RS_f
#print axioms source_RS_tangent
end KDC
