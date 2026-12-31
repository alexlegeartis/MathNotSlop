import Projections
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
structure QData (B H : Type) [NormedRing B] [NormedAlgebra ℂ B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  π : B→ₐ[ℂ] A H
  k : ℕ
  bound : ∀ a, ‖π a‖≤((k:ℝ)+1)*‖a‖
  onto : Function.Surjective π
def base (q : QData B H) : Id B :=
  kerS (pS q.π LinearMap.id q.k (fun a => by rw [pLin_id]; exact q.bound a))
theorem base_mem (q : QData B H) (a : B) : a∈(base q).val ↔ q.π a=0 := by
  change pLin q.π LinearMap.id a=0 ↔ q.π a=0
  rw [pLin_id,norm_eq_zero]
def linS (q : QData B H) (v : Sphere H) : S B q.k :=
  pS q.π (orth v) q.k (fun a => by
    refine (pLin_bound q.π (orth v) (C:=1) le_rfl (by positivity) q.bound
      (fun y => by simpa using orth_contract v y) a).trans ?_
    simp)
def line (q : QData B H) (v : Sphere H) : Id B := kerS (linS q v)
theorem line_mem (q : QData B H) (v : Sphere H) (a : B) :
    a∈(line q v).val ↔ scalar (q.π a)=0 ∧ ∃ c : ℂ, vec (q.π a)=c • v.val := by
  unfold line linS
  rw [pS_mem_ker,orth_ker]
theorem line_cont (q : QData B H) :
    @Continuous (Sphere H) (Id B) inferInstance (tauInf B) (line q) := by
  have hc : Continuous (linS q) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    change Continuous (fun v : Sphere H => ‖scalar (q.π a)‖+‖orth v (vec (q.π a))‖)
    exact continuous_const.add (orth_cont_in_v _).norm
  letI : TopologicalSpace (Id B) := tauInf B
  exact kerS_continuous.comp hc
theorem line_ne_base (q : QData B H) (v : Sphere H) : line q v≠base q := by
  obtain ⟨a,ha⟩ := q.onto (make 0 v.val)
  have hl : a∈(line q v).val := (line_mem q v a).mpr ⟨by simp [ha],1,by simp [ha]⟩
  intro he
  rw [he,base_mem,ha] at hl
  have hv := congrArg vec hl
  simp at hv
  have h := v.2
  rw [hv,norm_zero] at h
  norm_num at h
def idQ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : QData (A H) H :=
  ⟨AlgHom.id ℂ _,0,fun a => by simp,Function.surjective_id⟩
theorem base_idQ : base (idQ H)=zeroId (A H) := by
  apply Subtype.ext
  ext a
  rw [base_mem,zeroId_mem]
  rfl
def Excluded (q : QData B H) (U : Set (Id B)) : Set (Sphere H) := {v | line q v∉U}
theorem excluded_closed (q : QData B H) {U : Set (Id B)}
    (hU : @IsOpen _ (tauInf B) U) : IsClosed (Excluded q U) := by
  letI : TopologicalSpace (Id B) := tauInf B
  exact (hU.preimage (line_cont q)).isClosed_compl
theorem separation (q : QData B H) (v : Sphere H) :
    ∃ C : Set B, IsCompact C ∧ base q∈avoid C ∧ line q v∉avoid C := by
  obtain ⟨a,ha⟩ := q.onto (make 0 v.val)
  have hbase : a∉(base q).val := by
    rw [base_mem,ha]
    intro he
    have hv := congrArg vec he
    simp at hv
    have hh := v.2
    rw [hv,norm_zero] at hh
    norm_num at hh
  have hline : a∈(line q v).val := (line_mem q v a).mpr ⟨by simp [ha],1,by simp [ha]⟩
  refine ⟨{a},isCompact_singleton,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro b hb hba
    exact hbase (by simpa only [mem_singleton_iff.mp hba] using hb)
  · intro he
    exact Set.disjoint_left.mp he hline (mem_singleton _)
end
end Beckhoff
