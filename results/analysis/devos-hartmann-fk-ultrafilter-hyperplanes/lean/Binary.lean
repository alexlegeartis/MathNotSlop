import Characters
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Data.Bool.Basic
open Filter Set Topology
namespace FKHyper
noncomputable section
abbrev Bits := ℕ → Bool

def valBit (u : Bool) : ℂ := if u then 1 else 0

def binary (x : Bits) : Bounded := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => valBit (x n)) 1
    (fun n => by cases x n <;> simp [valBit])

@[simp] lemma binary_apply (x : Bits) (n : ℕ) : binary x n=valBit (x n) := rfl

lemma chi_binary (u : Ultrafilter ℕ) (x : Bits) : chi u (binary x)=0 ∨ chi u (binary x)=1 := by
  rcases u.mem_or_compl_mem {n | x n=true} with h|h
  · right
    apply chi_unique
    apply tendsto_const_nhds.congr'
    have he : {n | x n=true}∈(u:Filter ℕ) := h
    filter_upwards [he] with n hn
    simp [binary_apply,valBit,show x n=true from hn]
  · left
    apply chi_unique
    apply tendsto_const_nhds.congr'
    have he : {n | x n=true}ᶜ∈(u:Filter ℕ) := h
    filter_upwards [he] with n hn
    have H : x n=false := Bool.eq_false_of_not_eq_true hn
    simp [binary_apply,valBit,H]

def xor (x y : Bits) : Bits := fun n => Bool.xor (x n) (y n)

lemma binary_xor (x y : Bits) : binary (xor x y)=binary x+binary y-(2:ℂ)•(binary x*binary y) := by
  ext n
  simp only [binary_apply,xor,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.mul_apply,smul_eq_mul]
  cases x n <;> cases y n <;> norm_num [valBit,Bool.xor]

def blockBit (i : ℕ) : Bits := fun n => decide (n.unpair.1=i)
lemma binary_block (i : ℕ) : binary (blockBit i)=indicator i := by
  ext n
  simp only [binary_apply,indicator_apply,blockBit,valBit]
  by_cases h : n.unpair.1=i <;> simp [h]

def bitFlip (b : Bits) (x : Bits) : Bits := xor x b

lemma flip_involutive (b : Bits) : Function.Involutive (bitFlip b) := by
  intro x
  funext n
  change Bool.xor (Bool.xor (x n) (b n)) (b n)=x n
  cases x n <;> cases b n <;> decide

lemma flip_continuous (b : Bits) : Continuous (bitFlip b) := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := fun z : Bool => Bool.xor z (b n))).comp (continuous_apply n)

def flipHomeo (b : Bits) : Bits ≃ₜ Bits where
  toFun := bitFlip b
  invFun := bitFlip b
  left_inv := flip_involutive b
  right_inv := flip_involutive b
  continuous_toFun := flip_continuous b
  continuous_invFun := flip_continuous b

def slice (i j : ℕ) : Set Bits := {x | binary x ∈ hyper i j}

lemma slice_flip (i j : ℕ) (hij : i≠j) (x : Bits) :
    bitFlip (blockBit i) x∈slice i j ↔ x∉slice i j := by
  have H (k : ℕ) : character k (binary (bitFlip (blockBit i) x)) =
      character k (binary x)+ (if k=i then 1 else 0) - 2*character k (binary x)*(if k=i then 1 else 0) := by
    rw [bitFlip,binary_xor,binary_block,map_sub,map_add,map_smul,character_mul,character_apply k (indicator i),chi_indicator]
    simp only [smul_eq_mul]
    ring
  change binary (bitFlip (blockBit i) x)∈hyper i j ↔ binary x∉hyper i j
  rw [hyper_mem,hyper_mem,H i,H j,if_pos rfl,if_neg hij.symm]
  have hi := chi_binary (U i) x
  have hj := chi_binary (U j) x
  change character i (binary x)=0 ∨ character i (binary x)=1 at hi
  change character j (binary x)=0 ∨ character j (binary x)=1 at hj
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp [hi,hj] <;> norm_num

lemma slice_compl_nonmeagre (i j : ℕ) (hij : i≠j) : ¬ IsMeagre (slice i j)ᶜ := by
  intro h
  have he : (bitFlip (blockBit i)) ⁻¹' (slice i j)ᶜ = slice i j := by
    ext x
    simp only [mem_preimage,mem_compl_iff,slice_flip i j hij,not_not]
  have H := tendsto_residual_of_isOpenMap (flipHomeo (blockBit i)).continuous (flipHomeo (blockBit i)).isOpenMap
  have hm : IsMeagre (slice i j) := by
    change ∀ᶠ x in residual Bits, x∉slice i j
    change ∀ᶠ x in residual Bits, x∉(slice i j)ᶜ at h
    have hh := H.eventually h
    filter_upwards [hh] with x hx hx'
    apply hx
    exact (show x∈ (bitFlip (blockBit i)) ⁻¹' (slice i j)ᶜ by rw [he]; exact hx')
  have hn := hm.union h
  rw [union_compl_self] at hn
  exact (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty) hn

lemma slice_nonmeagre (i j : ℕ) (hij : i≠j) : ¬ IsMeagre (slice i j) := by
  intro h
  have he : (bitFlip (blockBit i)) ⁻¹' slice i j = (slice i j)ᶜ := by
    ext x; exact slice_flip i j hij x
  have H := tendsto_residual_of_isOpenMap (flipHomeo (blockBit i)).continuous (flipHomeo (blockBit i)).isOpenMap
  have hm : IsMeagre (slice i j)ᶜ := by
    change ∀ᶠ x in residual Bits, x∉(slice i j)ᶜ
    change ∀ᶠ x in residual Bits, x∉slice i j at h
    have hh := H.eventually h
    filter_upwards [hh] with x hx hx'
    apply hx
    exact (show x∈(bitFlip (blockBit i)) ⁻¹' slice i j by rw [he]; exact hx')
  exact slice_compl_nonmeagre i j hij hm

end
end FKHyper
