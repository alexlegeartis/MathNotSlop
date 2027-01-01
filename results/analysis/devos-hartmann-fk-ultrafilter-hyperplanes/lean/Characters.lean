import Core
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Isomorphisms
open Filter Set Topology
namespace FKHyper
noncomputable section

lemma block_range (i : ℕ) : block i = Set.range (Nat.pair i) := by
  ext n
  constructor
  · intro hn
    refine ⟨n.unpair.2,?_⟩
    have he : n.unpair.1=i := hn
    rw [← he,Nat.pair_unpair]
  · rintro ⟨k,rfl⟩
    simp [block]

lemma block_infinite (i : ℕ) : (block i).Infinite := by
  rw [block_range]
  apply Set.infinite_range_of_injective
  intro a b h
  have E := congrArg Nat.unpair h
  simpa only [Nat.unpair_pair,Prod.mk.injEq,true_and] using E

lemma blocks_partition (n : ℕ) : ∃! i, n ∈ block i :=
  ⟨n.unpair.1,rfl,fun _ h => h.symm⟩

def indicator (i : ℕ) : Bounded :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if n.unpair.1=i then (1:ℂ) else 0) 1
    (fun n => by split_ifs <;> norm_num)

@[simp] lemma indicator_apply (i n : ℕ) : indicator i n = if n.unpair.1=i then (1:ℂ) else 0 := rfl

lemma indicator_norm (i : ℕ) : ‖indicator i‖≤1 := (BoundedContinuousFunction.norm_le (by norm_num)).2
  (fun n => by simp only [indicator_apply]; split_ifs <;> norm_num)

lemma chi_indicator (i j : ℕ) : chi (U i) (indicator j)= if i=j then 1 else 0 := by
  apply chi_unique
  refine tendsto_const_nhds.congr' ?_
  have H : block i ∈ (U i : Filter ℕ) := U_block i
  filter_upwards [H] with n hn
  have he : n.unpair.1=i := hn
  simp [indicator_apply,he]

def character (i : ℕ) : Bounded →L[ℂ] ℂ :=
  ( { toFun := chi (U i)
      map_add' := chi_add (U i)
      map_smul' := chi_smul (U i) } : Bounded →ₗ[ℂ] ℂ).mkContinuous 1 (fun f => by simpa using chi_bound (U i) f)

@[simp] lemma character_apply (i : ℕ) (f : Bounded) : character i f=chi (U i) f := rfl

lemma character_mul (i : ℕ) (f g : Bounded) : character i (f*g)=character i f * character i g := chi_mul _ _ _
lemma character_one (i : ℕ) : character i 1=1 := chi_const _ _
lemma character_star (i : ℕ) (f : Bounded) : character i (star f)=star (character i f) := chi_star _ _

def gap (i j : ℕ) : Bounded →L[ℂ] ℂ := character i-character j

def hyper (i j : ℕ) : Submodule ℂ Bounded := (gap i j).ker

@[simp] lemma hyper_mem (i j : ℕ) (f : Bounded) : f ∈ hyper i j ↔ character i f=character j f := by
  change character i f-character j f=0 ↔ _
  exact sub_eq_zero

lemma hyper_closed (i j : ℕ) : IsClosed (hyper i j : Set Bounded) := (gap i j).isClosed_ker

instance (i j : ℕ) : CompleteSpace (hyper i j) := by
  unfold hyper
  infer_instance

lemma hyper_eval_cont (i j n : ℕ) : Continuous (fun x : hyper i j => x.val n) :=
  (BoundedContinuousFunction.evalCLM ℂ n).continuous.comp continuous_subtype_val

lemma hyper_convergent (i j : ℕ) (f : Bounded) (z : ℂ) (h : Tendsto f atTop (𝓝 z)) :
    f∈hyper i j := by rw [hyper_mem,character_apply,character_apply,chi_convergent i f z h,chi_convergent j f z h]

lemma hyper_finite (i j : ℕ) (f : Bounded) (h : ∀ᶠ n in atTop, f n=0) : f∈hyper i j := by
  apply hyper_convergent i j f 0
  exact tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm)

lemma gap_indicator (i j : ℕ) (hij : i≠j) : gap i j (indicator i)=1 := by
  change chi (U i) (indicator i)-chi (U j) (indicator i)=1
  rw [chi_indicator,chi_indicator,if_pos rfl,if_neg hij.symm,sub_zero]

lemma hyper_proper (i j : ℕ) (hij : i≠j) : hyper i j≠⊤ := by
  intro h
  have H : indicator i∈hyper i j := by rw [h]; trivial
  change gap i j (indicator i)=0 at H
  rw [gap_indicator i j hij] at H
  exact one_ne_zero H

lemma gap_surj (i j : ℕ) (hij : i≠j) : Function.Surjective (gap i j) := by
  intro z
  refine ⟨z • indicator i,?_⟩
  rw [map_smul,gap_indicator i j hij,smul_eq_mul,mul_one]

def quotientEquiv (i j : ℕ) (hij : i≠j) : (Bounded ⧸ hyper i j) ≃ₗ[ℂ] ℂ :=
  (gap i j).toLinearMap.quotKerEquivOfSurjective (gap_surj i j hij)

lemma hyper_one (i j : ℕ) : (1:Bounded)∈hyper i j := by rw [hyper_mem,character_one,character_one]
lemma hyper_mul (i j : ℕ) {f g : Bounded} (hf : f∈hyper i j) (hg : g∈hyper i j) : f*g∈hyper i j := by
  rw [hyper_mem] at hf hg ⊢
  rw [character_mul,character_mul,hf,hg]
lemma hyper_star (i j : ℕ) {f : Bounded} (hf : f∈hyper i j) : star f∈hyper i j := by
  rw [hyper_mem] at hf ⊢
  rw [character_star,character_star,hf]

end
end FKHyper
