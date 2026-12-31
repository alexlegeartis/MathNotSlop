import Binary
import Mathlib.Data.List.OfFn

namespace EMS
open Set Filter Topology

/-- The compact binary ternary-cylinder intersection. Its branch subset
will have only countably many extra limit points. -/
noncomputable def K : Set ℝ := ⋂ n : ℕ, ⋃ b : Fin n→Bool, box (List.ofFn b)
def Branch : Set ℝ := {x | ∀ k : ℕ, ∃ w : Word,k≤ones w ∧ x∈box w}

lemma K_words {x : ℝ} : x∈K ↔ ∀ n : ℕ, ∃ w : Word,w.length=n ∧ x∈box w := by
  simp only [K,mem_iInter,mem_iUnion]
  constructor
  · intro h n
    obtain ⟨b,hb⟩ := h n
    exact ⟨List.ofFn b,by simp,hb⟩
  · intro h n
    obtain ⟨w,hw,hx⟩ := h n
    subst n
    exact ⟨w.get,by simpa [List.ofFn_get] using hx⟩

lemma K_closed : IsClosed K := isClosed_iInter fun _=>isClosed_iUnion_of_finite fun _=>isClosed_Icc
lemma K_subset_root : K⊆box [] := by
  intro x hx
  obtain ⟨w,hw,hxw⟩ := K_words.mp hx 0
  exact box_root w hxw
lemma K_compact : IsCompact K := isCompact_Icc.of_isClosed_subset K_closed K_subset_root
lemma branch_subset_K : Branch⊆K := by
  intro x hx
  apply K_words.mpr
  intro n
  obtain ⟨w,hw,hxw⟩ := hx n
  have hlen := ones_le_len w
  refine ⟨w.take n,by simp [Nat.min_eq_left (show n≤w.length by omega)],?_⟩
  exact prefix_nested (List.take_prefix n w) hxw

lemma branch_child_high {x : ℝ} (hx : x∈Branch) (n : ℕ) :
    ∃ s : Node,∃ i : ℕ,n<ones (child s i).val ∧ x∈box (child s i).val := by
  obtain ⟨w,hw,hxw⟩ := hx (n+1)
  obtain ⟨s,j,he⟩ := split_zeros w
  have hs : ones s.val=ones w := by rw [he,ones_append,ones_zero_block,Nat.add_zero]
  have hsn : s.val≠[] := by intro h; rw [h,ones_nil] at hs; omega
  obtain ⟨p,i,hpi⟩ := valid_nonroot_child s.property hsn
  have hsPre : s.val<+:w := ⟨List.replicate j false,he.symm⟩
  have hxS := prefix_nested hsPre hxw
  exact ⟨p,i,by change n<ones (childWord p.val i); rw [←hpi]; omega,by simpa only [child,hpi] using hxS⟩

lemma word_count_zero {w : Word} (h : ones w=0) : w=List.replicate w.length false := by
  apply List.eq_replicate_length.mpr
  intro b hb
  cases b
  · rfl
  · exact False.elim ((List.count_eq_zero.mp h) hb)

/-- Every compact-limit point not of unbounded tree count is a left
endpoint of a finite cylinder. -/
theorem K_diff_branch_endpoints : K\Branch⊆range lo := by
  classical
  intro x hx
  obtain ⟨hxK,hxB⟩ := hx
  change ¬ (∀ k : ℕ,∃ w : Word,k≤ones w ∧ x∈box w) at hxB
  push Not at hxB
  obtain ⟨k,hk⟩ := hxB
  let C := (Finset.range k).filter fun j=>∃ w : Word,ones w=j ∧ x∈box w
  have hx0 := K_subset_root hxK
  have hkn : 0<k := by
    by_contra hn
    exact hk [] (by rw [ones_nil]; omega) hx0
  have h0 : 0∈C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),[],rfl,hx0⟩
  let m := C.max' ⟨0,h0⟩
  have hm : m∈C := Finset.max'_mem ..
  obtain ⟨w,hw,hxw⟩ := (Finset.mem_filter.mp hm).2
  obtain ⟨s,j,he⟩ := split_zeros w
  have hsM : ones s.val=m := by rw [he,ones_append,ones_zero_block,Nat.add_zero] at hw; exact hw
  have hxS : x∈box s.val := prefix_nested (show s.val<+:w from ⟨_,he.symm⟩) hxw
  have maxcount (v : Word) (hv : x∈box v) : ones v≤m := by
    have hlt : ones v<k := by
      by_contra hn
      exact hk v (by omega) hv
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,v,rfl,hv⟩)
  have hl (v : Word) (hv : x∈box v) (hlen : s.val.length≤v.length) : lo v=lo s.val := by
    obtain ⟨u,hu⟩ := prefix_of_le_len hxS hv hlen
    have hc := maxcount v hv
    rw [←hu,ones_append,hsM] at hc
    have hu0 : ones u=0 := by omega
    rw [←hu,word_count_zero hu0,lo_zero_suffix]
  have hxge : lo s.val≤x := hxS.1
  have hxle : x≤lo s.val := by
    by_contra hn
    have hpos : 0<x-lo s.val := by linarith
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0<8*(x-lo s.val) by positivity) (show (1/3:ℝ)<1 by norm_num)
    obtain ⟨v,hvlen,hv⟩ := K_words.mp hxK (n+s.val.length)
    have he := hl v hv (by omega)
    have hlen : len v < x-lo s.val := by
      rw [len_formula,hvlen,pow_add]
      have hpow : (1/3:ℝ)^s.val.length≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnon : 0≤(1/3:ℝ)^n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow hnon]
    have hhi := hv.2
    rw [he] at hhi
    linarith
  exact ⟨s.val,le_antisymm hxle hxge |>.symm⟩

lemma childWord_injective (s t : Node) (i j : ℕ) (h : childWord s.val i=childWord t.val j) : s=t ∧ i=j := by
  have he : ones s.val=ones t.val := by
    have hc := congrArg ones h
    simp at hc
    omega
  let x := lo (childWord s.val i)
  have hxi : x∈box (child s i).val := ⟨le_rfl,by change x≤x+len _; have := len_pos (child s i).val; linarith⟩
  have hxj : x∈box (child t j).val := by change x∈box (childWord t.val j); rw [←h]; exact hxi
  have hs : s=t := Subtype.ext (valid_compare_eq (child_nested_tree s i hxi) (child_nested_tree t j hxj) s.property t.property he)
  subst t
  have hc := congrArg List.length h
  simp [childWord] at hc
  exact ⟨rfl,by omega⟩

/-- Every sequence starting at the root and taking these tree children
has a common ternary point, belonging to Branch. -/
theorem child_chain_point (s : ℕ→Node) (h0 : s 0=root) (h : ∀ k,∃ i,s (k+1)=child (s k) i) :
    ∃ x∈Branch,∀ k : ℕ,x∈box (s k).val := by
  have hnest (k : ℕ) : box (s (k+1)).val⊆box (s k).val := by
    obtain ⟨i,hi⟩ := h k
    rw [hi]; exact child_nested_tree _ _
  have hpos (k : ℕ) : (box (s k).val).Nonempty := ⟨lo _,le_rfl,by have := len_pos (s k).val; linarith⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k=>box (s k).val)
    hnest hpos isCompact_Icc (fun _=>isClosed_Icc)
  have hxbox : ∀ k,x∈box (s k).val := mem_iInter.mp hx
  have hc (k : ℕ) : ones (s k).val=k := by
    induction k with
    | zero => rw [h0]; rfl
    | succ k ih => obtain ⟨i,hi⟩ := h k; rw [hi,child_ones,ih]
  exact ⟨x,fun k=>⟨(s k).val,(hc k).ge,hxbox k⟩,hxbox⟩

end EMS
