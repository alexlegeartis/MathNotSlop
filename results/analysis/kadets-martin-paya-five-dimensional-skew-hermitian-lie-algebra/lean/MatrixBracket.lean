import Base
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
namespace KMP
open scoped InnerProductSpace Matrix.Norms.Frobenius
open Matrix
noncomputable section

abbrev Mat (n:ℕ) := Matrix (Fin n) (Fin n) ℝ
def comm {n:ℕ} (A B:Mat n) : Mat n := A*B-B*A
structure SkewClosed {n:ℕ} (L:Submodule ℝ (Mat n)) : Prop where
  skew : ∀ A∈L, Aᵀ = -A
  closed : ∀ A∈L, ∀ B∈L, comm A B∈L

abbrev Flat (n:ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
def flat (n:ℕ) : Mat n ≃ₗ[ℝ] Flat n where
  toFun A := WithLp.toLp 2 (fun p=>A p.1 p.2)
  invFun v := fun i j=>v (i,j)
  left_inv A := rfl
  right_inv v := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl

@[simp] lemma flat_apply (n:ℕ) (A:Mat n) (p:Fin n × Fin n) : flat n A p=A p.1 p.2 := rfl
lemma flat_inner (n:ℕ) (A B:Mat n) :
    ⟪flat n A,flat n B⟫_ℝ = Matrix.trace (Aᵀ*B) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply,flat_apply,Fintype.sum_prod_type,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma trace_cyclic {n:ℕ} {L:Submodule ℝ (Mat n)} (h:SkewClosed L)
    (A B C:Mat n) (ha:A∈L) (hb:B∈L) (hc:C∈L) :
    Matrix.trace ((comm A B)ᵀ*C) = Matrix.trace ((comm B C)ᵀ*A) := by
  rw [h.skew _ (h.closed A ha B hb), h.skew _ (h.closed B hb C hc)]
  simp only [comm,Matrix.neg_mul,Matrix.trace_neg,Matrix.sub_mul,Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle B A C,Matrix.trace_mul_cycle B C A]

variable {n:ℕ} (L:Submodule ℝ (Mat n))
def flSub : Submodule ℝ (Flat n) := L.map (flat n).toLinearMap
def eflat : L ≃ₗ[ℝ] flSub L := Submodule.equivMapOfInjective (flat n).toLinearMap (flat n).injective L
def mat : flSub L →ₗ[ℝ] Mat n := L.subtype.comp (eflat L).symm.toLinearMap

lemma mat_mem (x:flSub L) : mat L x∈L := ((eflat L).symm x).property
lemma mat_inj : Function.Injective (mat L) := Subtype.val_injective.comp (eflat L).symm.injective
lemma flat_mat (x:flSub L) : flat n (mat L x)=x.val :=
  Submodule.map_equivMapOfInjective_symm_apply (flat n).toLinearMap (flat n).injective L x
lemma mat_eflat (x:L) : mat L (eflat L x)=x.val := by simp [mat]
lemma finrank_flSub : Module.finrank ℝ (flSub L)=Module.finrank ℝ L := (eflat L).finrank_eq.symm

def mbr (h:SkewClosed L) (x y:flSub L) : flSub L :=
  eflat L ⟨comm (mat L x) (mat L y),h.closed _ (mat_mem L x) _ (mat_mem L y)⟩
lemma mat_mbr (h:SkewClosed L) (x y:flSub L) : mat L (mbr L h x y)=comm (mat L x) (mat L y) := mat_eflat L _

def bracket (h:SkewClosed L) : CompactBracket (flSub L) where
  br := mbr L h
  add_left := by
    intro x y z; apply mat_inj L
    simp only [mat_mbr,map_add,comm]
    noncomm_ring
  add_right := by
    intro x y z; apply mat_inj L
    simp only [mat_mbr,map_add,comm]
    noncomm_ring
  smul_left := by
    intro c x y; apply mat_inj L
    simp only [mat_mbr,map_smul,comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  smul_right := by
    intro c x y; apply mat_inj L
    simp only [mat_mbr,map_smul,comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  alt := by
    intro x; apply mat_inj L
    simp [mat_mbr,comm]
  jacobi := by
    intro x y z; apply mat_inj L
    simp only [mat_mbr,map_add,comm]
    noncomm_ring
  cyclic := by
    intro x y z
    change ⟪(mbr L h x y).val,z.val⟫_ℝ = ⟪(mbr L h y z).val,x.val⟫_ℝ
    rw [← flat_mat L (mbr L h x y),← flat_mat L z,← flat_mat L (mbr L h y z),← flat_mat L x,
      flat_inner,flat_inner,mat_mbr,mat_mbr]
    exact trace_cyclic h _ _ _ (mat_mem L _) (mat_mem L _) (mat_mem L _)
  cont := by
    have hm : Continuous (mat L) := (mat L).continuous_of_finiteDimensional
    have h1 : Continuous (fun p:flSub L × flSub L=> mat L p.1) := hm.comp continuous_fst
    have h2 : Continuous (fun p:flSub L × flSub L=> mat L p.2) := hm.comp continuous_snd
    have hc : Continuous (fun p:flSub L × flSub L=>comm (mat L p.1) (mat L p.2)) :=
      (h1.mul h2).sub (h2.mul h1)
    have hflat : Continuous (flat n) := (flat n).toLinearMap.continuous_of_finiteDimensional
    apply continuous_induced_rng.mpr
    change Continuous (fun p:flSub L × flSub L => (mbr L h p.1 p.2).val)
    have he : (fun p:flSub L × flSub L => (mbr L h p.1 p.2).val) =
        (fun p:flSub L × flSub L => flat n (comm (mat L p.1) (mat L p.2))) := by
      funext p
      rw [← flat_mat L (mbr L h p.1 p.2),mat_mbr]
    rw [he]
    exact hflat.comp hc

@[simp] lemma bracket_apply (h:SkewClosed L) (x y:flSub L) :
    mat L ((bracket L h).br x y)=comm (mat L x) (mat L y) := mat_mbr L h x y
end
end KMP
