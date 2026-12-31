import Sharp
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- In a compact full-dimensional coordinate body any feasible factor is at
-- most one: compare the reflected extrema of the last coordinate.
theorem feasible_le_one {m d : ℕ} {S : Set (Space m d)} (hS : Body S)
    {p : Space m d} {β : ℝ} (hf : Feasible S p β) : β≤1 := by
  obtain ⟨l,hl,hlo⟩ := hS.1.exists_isMinOn (hS.2.2.mono interior_subset) continuous_snd.continuousOn
  obtain ⟨u,hu,hhi⟩ := hS.1.exists_isMaxOn (hS.2.2.mono interior_subset) continuous_snd.continuousOn
  obtain ⟨z,hz⟩ := hS.2.2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let z' : Space m d := (z.1,z.2+ε/2)
  have hz' : z'∈S := hball (by
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist z.1 z.1) (dist (z.2+ε/2) z.2)<ε
    simp [Real.dist_eq,abs_of_pos hε,hε,show ε/2<ε by linarith])
  have hzl := hlo (interior_subset hz)
  have hzu := hhi hz'
  have hD : 0<u.2-l.2 := by change l.2≤z.2 at hzl; change z.2+ε/2≤u.2 at hzu; linarith
  have hrl := hhi (hf.2 l hl)
  have hru := hlo (hf.2 u hu)
  change (1+β)*p.2-β*l.2≤u.2 at hrl
  change l.2≤(1+β)*p.2-β*u.2 at hru
  have hh : β*(u.2-l.2)≤1*(u.2-l.2) := by linarith
  exact le_of_mul_le_mul_right hh hD

theorem feasible_set_closed {m d : ℕ} {S : Set (Space m d)} (hS : IsClosed S)
    (p : Space m d) : IsClosed {β : ℝ | Feasible S p β} := by
  have he : {β : ℝ | Feasible S p β}=
      {β | 0≤β} ∩ ⋂ x : S, (fun β : ℝ=>(1+β)•p-β•x.val) ⁻¹' S := by
    ext β
    simp [Feasible,Subtype.forall]
  rw [he]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun x=>hS.preimage (by fun_prop))

theorem feasible_zero {m d : ℕ} {S : Set (Space m d)} {p : Space m d} (hp : p∈S) :
    Feasible S p 0 := by
  exact ⟨le_rfl,fun _ _=>by simpa using hp⟩

theorem symAt_attained {m d : ℕ} {S : Set (Space m d)} (hS : Body S)
    {p : Space m d} (hp : p∈S) :
    Feasible S p (symAt S p) ∧ ∀ β,Feasible S p β → β≤symAt S p := by
  let U : Set ℝ := {β | Feasible S p β}
  have hsub : U⊆Icc 0 1 := fun _ h=>⟨h.1,feasible_le_one hS h⟩
  have hc : IsCompact U := isCompact_Icc.of_isClosed_subset (feasible_set_closed hS.1.isClosed p) hsub
  have hn : U.Nonempty := ⟨0,feasible_zero hp⟩
  have hB : BddAbove U := ⟨1,fun _ h=>(hsub h).2⟩
  change symAt S p∈U ∧ ∀ β,β∈U→β≤symAt S p
  exact ⟨hc.sSup_mem hn,fun β h=>le_csSup hB h⟩

def feasiblePairs {m d : ℕ} (S : Set (Space m d)) : Set (Space m d × ℝ) :=
  {z | z.1∈S ∧ Feasible S z.1 z.2}

theorem feasiblePairs_closed {m d : ℕ} {S : Set (Space m d)} (hS : IsClosed S) :
    IsClosed (feasiblePairs S) := by
  have he : feasiblePairs S=(S ×ˢ Ici 0) ∩ ⋂ x : S,(fun z : Space m d ×ℝ=>(1+z.2)•z.1-z.2•x.val) ⁻¹' S := by
    ext z
    simp [feasiblePairs,Feasible,Subtype.forall,and_assoc]
  rw [he]
  exact (hS.prod isClosed_Ici).inter (isClosed_iInter fun x=>hS.preimage (by fun_prop))

theorem sym_global_attained {m d : ℕ} {S : Set (Space m d)} (hS : Body S) :
    ∃ p : Space m d,MaxSymAt S p (sym S) := by
  let P := feasiblePairs S
  have hsub : P⊆S ×ˢ Icc 0 1 := fun _ hz=>⟨hz.1,hz.2.1,feasible_le_one hS hz.2⟩
  have hc : IsCompact P := (hS.1.prod isCompact_Icc).of_isClosed_subset
    (feasiblePairs_closed hS.1.isClosed) hsub
  obtain ⟨p,hp⟩ := hS.2.2.mono interior_subset
  have hn : P.Nonempty := ⟨(p,0),hp,feasible_zero hp⟩
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hn continuous_snd.continuousOn
  have hm : MaxSymAt S z.1 z.2 := ⟨hz.1,hz.2,fun x hx β hf=>hmax (show (x,β)∈P from ⟨hx,hf⟩)⟩
  rw [(sym_of_max hm).1]
  exact ⟨z.1,hm⟩

def SymmetryPoint {m d : ℕ} (S : Set (Space m d)) (p : Space m d) : Prop :=
  p∈S ∧ symAt S p=sym S

theorem symmetryPoint_iff_max {m d : ℕ} {S : Set (Space m d)} (hS : Body S)
    (p : Space m d) : SymmetryPoint S p ↔ MaxSymAt S p (sym S) := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := sym_global_attained hS
    have hh := (symAt_attained hS h.1).1
    rw [h.2] at hh
    exact ⟨h.1,hh,hq.2.2⟩
  · intro h
    exact ⟨h.1,(sym_of_max h).2⟩

theorem unique_symmetryPoint {m d : ℕ} {S : Set (Space m d)} (hS : Body S)
    {α : ℝ} (h : ExactUnique S α) :
    sym S=α ∧ ∀ p : Space m d,SymmetryPoint S p ↔ p=0 := by
  have he := sym_exact h
  refine ⟨he.1,fun p=>⟨?_,?_⟩⟩
  · intro hp
    have hf := (symmetryPoint_iff_max hS p).mp hp
    have hh := hf.2.1
    rw [he.1] at hh
    exact h.2.2.2 p hp.1 hh
  · rintro rfl
    exact ⟨h.1,he.2.trans he.1.symm⟩

#print axioms feasible_le_one
#print axioms sym_global_attained
#print axioms unique_symmetryPoint
end
end BF
