import Limit
import TrueBits
import Packing
import Shrink
namespace RationalSeq
open Set Filter Topology
noncomputable section
open scoped Classical
def allTrue : C := fun _=>true
def allGood : Arr := fun _ _=>true
lemma allTrue_inf : ¬FiniteBits allTrue := by simpa [FiniteBits,allTrue] using Set.infinite_univ (α:=ℕ)
lemma allGood_emptyRows : EmptyRows allGood := by
  have E : {j : ℕ | ∀ k, allGood j k=false}=∅ := by ext j; simp [allGood]
  unfold EmptyRows
  rw [E]
  exact Set.finite_empty
lemma gate_good {x : Arr} {z : C} :
    (gate x z : Set C) ⊆ FBits ↔ FiniteBits z ∨ EmptyRows x := by
  by_cases hz : FiniteBits z
  · exact ⟨fun _=>Or.inl hz,fun _=>(gate_finite hz).2⟩
  · rw [gate_good_lim hz, finite_limit_iff x z hz (limWord x z) (fun s k hk=>lim_eq hk)]
    simp [hz]
def rootSet (x : Arr) : Set C := rootMap '' (gate x allTrue : Set C)
def optSet (x : Arr) (xs : ℕ → Arr) (zs : ℕ → C) (b : ℕ) : Set C :=
    branchMap (pad (word x allTrue b)) b '' (gate (xs b) (zs b) : Set C)
def rootPoint (x : Arr) : C := rootMap (limWord x allTrue)
def optPoint (x : Arr) (xs : ℕ → Arr) (zs : ℕ → C) (b : ℕ) : C :=
    branchMap (pad (word x allTrue b)) b (limWord (xs b) (zs b))
def active (zs : ℕ→C) : Set ℕ := {b | ¬ FiniteBits (zs b)}
def unionSet (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) : Set C :=
  rootSet x ∪ ⋃ b, optSet x xs zs b
lemma root_derived (x : Arr) : derivedSet (rootSet x)={rootPoint x} := by
  rw [rootSet,root_deriv,derivative_gate allTrue_inf,image_singleton,rootPoint]
lemma derived_finite_empty {S : Set C} (h : S.Finite) : derivedSet S=∅ := by
  ext u
  constructor
  · intro hu
    exact False.elim (Set.Infinite.of_accPt (mem_derivedSet.mp hu) h)
  · simp
lemma opt_derived (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) (b : ℕ) :
    derivedSet (optSet x xs zs b) =
      if ¬FiniteBits (zs b) then {optPoint x xs zs b} else ∅ := by
  classical
  by_cases h:FiniteBits (zs b)
  · rw [if_neg (not_not.mpr h)]
    exact derived_finite_empty ((gate_finite h).1.image _)
  · rw [if_pos h,optSet,branch_deriv,derivative_gate h,image_singleton,optPoint]
lemma opt_ne_root (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) (b : ℕ) :
    optPoint x xs zs b ≠ rootPoint x := Ne.symm (root_branch_ne _ _ _ _)
lemma opt_inj (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) : Function.Injective (optPoint x xs zs) := by
  intro b k he
  by_contra hn
  exact branch_ne hn he
lemma root_word_mem (x : Arr) (b : ℕ) : rootMap (pad (word x allTrue b)) ∈ rootSet x :=
  ⟨_,subset_closure (word_mem x allTrue b),rfl⟩
lemma opt_tail (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    ∀ ε:ℝ, 0<ε → ∀ᶠ b in atTop, optSet x xs zs b ⊆ Metric.ball (rootPoint x) ε := by
  intro ε hε
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ)<1)
  filter_upwards [words_near_limit x allTrue allTrue_inf d,eventually_ge_atTop d] with b hB hb
  rintro y ⟨u,hu,rfl⟩
  exact (dist_cyl (branch_cyl hb hB (u:=u))).trans_lt hd
lemma union_closed (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) : IsClosed (unionSet x xs zs) := by
  apply shrink_closed (rootSet x) (optSet x xs zs) (rootPoint x)
  · rw [root_derived]; simp
  · exact opt_tail x xs zs
  · exact ((gate x allTrue).isCompact.image root_cont).isClosed
  · intro b
    exact ((gate (xs b) (zs b)).isCompact.image (branch_cont _ _)).isClosed
def assemble (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) : K C :=
  ⟨⟨unionSet x xs zs,(union_closed x xs zs).isCompact⟩,
    ⟨_,Or.inl (root_word_mem x 0)⟩⟩
lemma assemble_coe (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    (assemble x xs zs : Set C) = unionSet x xs zs := rfl
lemma assemble_infinite (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    (assemble x xs zs : Set C).Infinite := by
  exact ((infinite_image_iff root_inj.injOn).mpr (gate_infinite allTrue_inf)).mono subset_union_left
lemma assemble_deriv (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    derivedSet (assemble x xs zs : Set C) =
      insert (rootPoint x) (optPoint x xs zs '' active zs) := by
  rw [assemble_coe,unionSet,shrink (rootSet x) (optSet x xs zs) (rootPoint x)
      (by rw [root_derived];simp) (opt_tail x xs zs),root_derived]
  ext u
  simp only [mem_union,mem_singleton_iff,mem_iUnion,mem_insert_iff,mem_image,active,opt_derived]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb⟩
    by_cases h : ¬FiniteBits (zs b)
    · rw [if_pos h] at hb
      exact ⟨b,h,(mem_singleton_iff.mp hb).symm⟩
    · simp [if_neg h] at hb
  · rintro ⟨b,h,rfl⟩
    refine ⟨b,?_⟩
    have hb : ¬FiniteBits (zs b) := h
    simp [hb]
lemma assemble_good (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    (assemble x xs zs : Set C) ⊆ FBits ↔ EmptyRows x ∧ ∀ b∈active zs, EmptyRows (xs b) := by
  rw [assemble_coe,unionSet,union_subset_iff]
  have H0 : rootSet x⊆FBits ↔ EmptyRows x := by
    have H : rootSet x⊆FBits ↔ (gate x allTrue : Set C)⊆FBits := by
      constructor
      · intro h u hu
        exact (root_fin u).mp (h ⟨u,hu,rfl⟩)
      · rintro h _ ⟨u,hu,rfl⟩
        exact (root_fin u).mpr (h hu)
    rw [H,gate_good]
    simp [allTrue_inf]
  rw [H0]
  apply and_congr_right
  intro _
  constructor
  · intro h b hb
    have H : (gate (xs b) (zs b) : Set C) ⊆ FBits := by
      intro u hu
      exact (branch_fin _ _ _ (pad_finite _)).mp (h (mem_iUnion.mpr ⟨b,⟨u,hu,rfl⟩⟩))
    exact (gate_good.mp H).resolve_left hb
  · intro h v hv
    obtain ⟨b,u,hu,rfl⟩ := mem_iUnion.mp hv
    apply (branch_fin _ _ _ (pad_finite _)).mpr
    apply gate_good.mpr _ hu
    by_cases hb:FiniteBits (zs b)
    · exact Or.inl hb
    · exact Or.inr (h b hb)
lemma assemble_finite_iff (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    (derivedSet (assemble x xs zs : Set C)).Finite ↔ (active zs).Finite := by
  rw [assemble_deriv,Set.finite_insert,Set.finite_image_iff (opt_inj x xs zs).injOn]
lemma assemble_ncard (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) (h:(active zs).Finite) :
    (derivedSet (assemble x xs zs : Set C)).ncard = (active zs).ncard+1 := by
  rw [assemble_deriv,Set.ncard_insert_of_notMem (by rintro ⟨b,_,hB⟩; exact opt_ne_root x xs zs b hB)
    (h.image _),Set.ncard_image_of_injective _ (opt_inj x xs zs)]
theorem assemble_mem_iff (n : ℕ) (x : Arr) (xs : ℕ→Arr) (zs : ℕ→C) :
    assemble x xs zs ∈ A n FBits ↔
      (active zs).Finite ∧ (active zs).ncard+1≤n ∧
        EmptyRows x ∧ ∀ b∈active zs,EmptyRows (xs b) := by
  change ((assemble x xs zs : Set C)⊆FBits ∧ (assemble x xs zs : Set C).Infinite ∧
      (derivedSet (assemble x xs zs : Set C)).Finite ∧ (derivedSet (assemble x xs zs : Set C)).ncard≤n) ↔ _
  rw [assemble_good,assemble_finite_iff]
  constructor
  · rintro ⟨h,_,hf,hn⟩
    rw [assemble_ncard _ _ _ hf] at hn
    exact ⟨hf,hn,h⟩
  · rintro ⟨hf,hn,h⟩
    rw [←assemble_ncard _ _ _ hf] at hn
    exact ⟨h,assemble_infinite _ _ _,hf,hn⟩
end
end RationalSeq
