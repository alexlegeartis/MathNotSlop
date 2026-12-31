import Mathlib.Data.List.Infix
import Mathlib.Data.List.Induction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace EMS
open Set Filter Topology
abbrev Word := List Bool

noncomputable def step (p : ℝ × ℝ) (b : Bool) : ℝ × ℝ :=
  (p.1 + (if b then 2*p.2/3 else 0),p.2/3)
noncomputable def data (w : Word) : ℝ × ℝ := w.foldl step (-1/16,1/8)
noncomputable def lo (w : Word) : ℝ := (data w).1
noncomputable def len (w : Word) : ℝ := (data w).2
noncomputable def box (w : Word) : Set ℝ := Icc (lo w) (lo w+len w)

@[simp] lemma lo_nil : lo [] = -1/16 := rfl
@[simp] lemma len_nil : len [] = 1/8 := rfl
lemma data_snoc (w : Word) (b : Bool) : data (w++[b]) = step (data w) b := by
  simp [data,List.foldl_append]
lemma lo_snoc (w : Word) (b : Bool) : lo (w++[b])=lo w+(if b then 2*len w/3 else 0) := by
  rw [lo,data_snoc]; rfl
lemma len_snoc (w : Word) (b : Bool) : len (w++[b])=len w/3 := by
  rw [len,data_snoc]; rfl
lemma len_formula (w : Word) : len w=(1/8)*(1/3:ℝ)^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih => rw [len_snoc,ih,List.length_append]; simp [pow_succ]; ring
lemma len_pos (w : Word) : 0<len w := by rw [len_formula]; positivity
lemma child_nested (w : Word) (b : Bool) : box (w++[b])⊆box w := by
  intro x hx
  change lo (w++[b])≤x ∧ x≤lo (w++[b])+len (w++[b]) at hx
  rw [lo_snoc,len_snoc] at hx
  have hp := len_pos w
  change lo w≤x ∧ x≤lo w+len w
  cases b <;> simp at hx <;> constructor <;> linarith
lemma sibling_disjoint (w : Word) : Disjoint (box (w++[false])) (box (w++[true])) := by
  apply Set.disjoint_left.mpr
  intro x hf ht
  change lo (w++[false])≤x ∧ x≤lo (w++[false])+len (w++[false]) at hf
  change lo (w++[true])≤x ∧ x≤lo (w++[true])+len (w++[true]) at ht
  rw [lo_snoc,len_snoc] at hf ht
  have hp := len_pos w
  simp at hf ht
  linarith
lemma box_append_subset (u v : Word) : box (u++v)⊆box u := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih => rw [←List.append_assoc]; exact (child_nested _ _).trans ih
lemma prefix_nested {u v : Word} (h : u <+: v) : box v⊆box u := by
  obtain ⟨w,rfl⟩ := h
  exact box_append_subset u w
lemma box_root (w : Word) : box w⊆box [] := by simpa using box_append_subset [] w

/-- Two nested ternary cylinders containing a common point must have comparable words. -/
lemma comparable_aux (u v p : Word) {x : ℝ} (hu : x∈box (p++u)) (hv : x∈box (p++v)) : u<+:v ∨ v<+:u := by
  induction u generalizing p v with
  | nil => exact Or.inl (List.nil_prefix)
  | cons b u ih =>
    cases v with
    | nil => exact Or.inr (List.nil_prefix)
    | cons c v =>
      by_cases h : b=c
      · subst c
        have hu' : x∈box ((p++[b])++u) := by simpa [List.append_assoc] using hu
        have hv' : x∈box ((p++[b])++v) := by simpa [List.append_assoc] using hv
        rcases ih v (p++[b]) hu' hv' with ⟨s,hs⟩|⟨s,hs⟩
        · exact Or.inl ⟨s,by simp [hs]⟩
        · exact Or.inr ⟨s,by simp [hs]⟩
      · have hb : x∈box (p++[b]) := box_append_subset (p++[b]) u (by simpa [List.append_assoc] using hu)
        have hc : x∈box (p++[c]) := box_append_subset (p++[c]) v (by simpa [List.append_assoc] using hv)
        cases b <;> cases c
        · exact False.elim (h rfl)
        · exact False.elim (Set.disjoint_left.mp (sibling_disjoint p) hb hc)
        · exact False.elim (Set.disjoint_left.mp (sibling_disjoint p) hc hb)
        · exact False.elim (h rfl)
lemma comparable {u v : Word} {x : ℝ} (hu : x∈box u) (hv : x∈box v) : u<+:v ∨ v<+:u :=
  comparable_aux u v [] (by simpa using hu) (by simpa using hv)
lemma prefix_of_le_len {u v : Word} {x : ℝ} (hu : x∈box u) (hv : x∈box v) (h : u.length≤v.length) : u<+:v := by
  rcases comparable hu hv with hUV|⟨s,hs⟩
  · exact hUV
  · have hc : s.length=0 := by rw [←hs,List.length_append] at h; omega
    have he := List.length_eq_zero_iff.mp hc
    subst s
    simp at hs
    subst u
    exact ⟨[],by simp⟩

-- The countably branching tree consists of the empty word and words ending in true.
def Valid (w : Word) : Prop := w=[] ∨ ∃ u : Word,w=u++[true]
abbrev Node := {w : Word // Valid w}
noncomputable def root : Node := ⟨[],Or.inl rfl⟩
def childWord (w : Word) (i : ℕ) : Word := w++List.replicate i false++[true]
noncomputable def child (s : Node) (i : ℕ) : Node := ⟨childWord s.val i,Or.inr ⟨s.val++List.replicate i false,rfl⟩⟩
def ones (w : Word) : ℕ := w.count true
@[simp] lemma ones_nil : ones []=0 := rfl
@[simp] lemma ones_append (u v : Word) : ones (u++v)=ones u+ones v := by simp [ones,List.count_append]
@[simp] lemma ones_true : ones [true]=1 := rfl
@[simp] lemma ones_false : ones [false]=0 := rfl
@[simp] lemma ones_zero_block (i : ℕ) : ones (List.replicate i false)=0 := by simp [ones,List.count_replicate]
@[simp] lemma ones_child (w : Word) (i : ℕ) : ones (childWord w i)=ones w+1 := by simp [childWord]
lemma ones_le_len (w : Word) : ones w≤w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ones,List.count_cons] at * <;> omega
lemma valid_snoc (w : Word) : Valid (w++[true]) := Or.inr ⟨w,rfl⟩
lemma valid_count_zero {w : Word} (h : Valid w) (hc : ones w=0) : w=[] := by
  rcases h with rfl|⟨u,rfl⟩
  · rfl
  · simp at hc
lemma valid_prefix_eq {u v : Word} (h : u<+:v) (hv : Valid v) (he : ones u=ones v) : u=v := by
  obtain ⟨s,hs⟩ := h
  have hs0 : ones s=0 := by rw [←hs,ones_append] at he; omega
  by_cases hn : s=[]
  · subst s; simpa using hs
  · have hlast : s.getLast? = some true := by
      have hvn : v≠[] := by rw [←hs]; simp [hn]
      obtain ⟨v',hV⟩ := hv.resolve_left hvn
      have hh : v.getLast?=some true := by rw [hV]; simp
      rw [←hs,List.getLast?_append] at hh
      have hsne : s.getLast?.isSome := by simp [hn]
      simpa [Option.isSome_iff_ne_none.mp hsne] using hh
    have hm : true∈s := List.mem_of_getLast? hlast
    exact False.elim ((List.count_eq_zero.mp hs0) hm)

lemma valid_compare_eq {u v : Word} {x : ℝ} (hu : x∈box u) (hv : x∈box v) (hU : Valid u) (hV : Valid v)
    (he : ones u=ones v) : u=v := by
  rcases comparable hu hv with h|h
  · exact valid_prefix_eq h hV he
  · exact (valid_prefix_eq h hU he.symm).symm

/-- Every word is a valid prefix followed by an all-false suffix. -/
lemma split_zeros (w : Word) : ∃ s : Node,∃ i : ℕ,w=s.val++List.replicate i false := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨root,0,rfl⟩
  | append_singleton w b ih =>
    cases b
    · obtain ⟨s,i,he⟩ := ih
      exact ⟨s,i+1,by rw [he,List.replicate_succ',List.append_assoc]⟩
    · exact ⟨⟨w++[true],valid_snoc w⟩,0,by simp⟩
lemma valid_nonroot_child {w : Word} (hw : Valid w) (hn : w≠[]) : ∃ s : Node,∃ i : ℕ,w=childWord s.val i := by
  obtain ⟨u,rfl⟩ := hw.resolve_left hn
  obtain ⟨s,i,he⟩ := split_zeros u
  exact ⟨s,i,by rw [he]; rfl⟩
lemma child_prefix (s : Node) (i : ℕ) : s.val<+:(child s i).val := ⟨List.replicate i false++[true],by simp [child,childWord,List.append_assoc]⟩
lemma child_nested_tree (s : Node) (i : ℕ) : box (child s i).val⊆box s.val := prefix_nested (child_prefix s i)
lemma child_len (s : Node) (i : ℕ) : (child s i).val.length=s.val.length+i+1 := by simp [child,childWord,Nat.add_assoc]
lemma child_ones (s : Node) (i : ℕ) : ones (child s i).val=ones s.val+1 := by simp [child]

lemma lo_zero_suffix (w : Word) (i : ℕ) : lo (w++List.replicate i false)=lo w := by
  induction i with
  | zero => simp
  | succ i ih => rw [List.replicate_succ',←List.append_assoc,lo_snoc,ih]; simp

end EMS
