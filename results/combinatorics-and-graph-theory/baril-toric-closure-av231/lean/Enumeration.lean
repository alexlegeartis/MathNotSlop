import Automaton
open Set
namespace Toric
noncomputable section

/-- Exhaustive finite enumeration of all marked trees of height at most h. -/
def enumerateTrees (L : Type) [Fintype L] : ℕ → List (Tree L)
  | 0 => [Tree.nil]
  | h+1 => Tree.nil :: (Finset.univ.toList.flatMap fun a : L =>
      (enumerateTrees L h).flatMap fun l =>
      (enumerateTrees L h).map fun r => Tree.node a l r)

theorem mem_enumerateTrees {L : Type} [Fintype L] (t : Tree L) :
    ∀ h : ℕ, t.height≤h → t∈enumerateTrees L h := by
  classical
  induction t using Tree.ind with
  | hn =>
    intro h hh
    cases h <;> simp [enumerateTrees]
  | hi a l r hl hr =>
    intro h hh
    cases h with
    | zero =>
      rw [Tree.node_height] at hh
      omega
    | succ h =>
      have hh' : max l.height r.height≤h := by
        rw [Tree.node_height] at hh
        omega
      have hl' := hl h ((le_max_left ..).trans hh')
      have hr' := hr h ((le_max_right ..).trans hh')
      simp only [enumerateTrees,List.mem_cons,List.mem_flatMap,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
      exact Or.inr ⟨a,l,hl',r,hr',rfl⟩

def codeList (compiler : CompilerInput) : List (Tree Flags) :=
  let A := compiler.compile basisF
  (enumerateTrees Flags A.states).filter (fun t => A.accept (A.run t))

theorem codeList_exact (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (compiler : CompilerInput) (t : Tree Flags) :
    t∈codeList compiler ↔ BasisCode t := by
  let A := compiler.compile basisF
  change t∈(enumerateTrees Flags A.states).filter _ ↔ _
  rw [List.mem_filter]
  constructor
  · intro h
    exact (compile_basis compiler t).1 h.2
  · intro h
    obtain ⟨k,hk⟩ := encoding_bounded basis sep
    have hh : ∀ t, A.accepts t → t.size≤k := fun t ht =>
      hk t ((compile_basis compiler t).1 ht)
    have ht : A.accepts t := (compile_basis compiler t).2 h
    have hheight := accepted_height_bound A k hh ht
    exact ⟨mem_enumerateTrees t A.states (by omega),ht⟩

def decodePerm (t : Tree Flags) : Perm := by
  classical
  exact if h : Valid t then canon (decoded t h) else canon (treeOrders Shape.nil)

theorem decodePerm_eq (t : Tree Flags) (h : Valid t) : decodePerm t=canon (decoded t h) := by
  classical
  simp [decodePerm,h]

def basisListRaw (compiler : CompilerInput) : List Perm :=
  (codeList compiler).map decodePerm

def Equivalent (P Q : Perm) : Prop := Contains P Q ∧ Contains Q P

theorem equiv_refl (P : Perm) : Equivalent P P :=
  ⟨contains_refl P,contains_refl P⟩
theorem equiv_symm {P Q : Perm} (h : Equivalent P Q) : Equivalent Q P := ⟨h.2,h.1⟩
theorem equiv_trans {P Q R : Perm} (h : Equivalent P Q) (g : Equivalent Q R) :
    Equivalent P R := ⟨contains_trans h.1 g.1,contains_trans g.2 h.2⟩

theorem raw_basis_sound (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (compiler : CompilerInput) (P : Perm) (h : P∈basisListRaw compiler) :
    Minimal (Torus Av231) P := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨hv,hm⟩ := (codeList_exact basis sep compiler t).1 ht
  rwa [decodePerm_eq t hv]

theorem raw_basis_complete (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (tree : Tree231Input) (compiler : CompilerInput) {P : Perm}
    (h : Minimal (Torus Av231) P) :
    ∃ Q∈basisListRaw compiler, Equivalent P Q := by
  obtain ⟨t,hv,ht,h1,h2⟩ := complete_encoding tree h
  refine ⟨decodePerm t,List.mem_map.mpr ⟨t,(codeList_exact basis sep compiler t).2 ht,rfl⟩,?_⟩
  rw [decodePerm_eq t hv]
  exact ⟨h2,h1⟩

/-- Remove duplicate permutation types (mutual containment of equal-length
    permutations). This is a finite comparison of two strict orders. -/
def dedupIso : List Perm → List Perm
  | [] => []
  | a::xs => by
    classical
    let ys := dedupIso xs
    exact if ∃ b∈ys, Equivalent a b then ys else a::ys

theorem dedup_sub (xs : List Perm) : ∀ a∈dedupIso xs, a∈xs := by
  classical
  induction xs with
  | nil => simp [dedupIso]
  | cons x xs ih =>
    intro a ha
    unfold dedupIso at ha
    dsimp only at ha
    split at ha
    · exact List.mem_cons_of_mem _ (ih _ ha)
    · rcases List.mem_cons.mp ha with h|h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem dedup_cover (xs : List Perm) : ∀ a∈xs, ∃ b∈dedupIso xs, Equivalent a b := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · unfold dedupIso
      dsimp only
      split
      · assumption
      · exact ⟨a,by simp,equiv_refl a⟩
    · obtain ⟨b,hb,hab⟩ := ih a ha
      unfold dedupIso
      dsimp only
      split
      · exact ⟨b,hb,hab⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,hab⟩

theorem dedup_distinct (xs : List Perm) :
    (dedupIso xs).Pairwise (fun a b => ¬Equivalent a b) := by
  classical
  induction xs with
  | nil => simp [dedupIso]
  | cons x xs ih =>
    unfold dedupIso
    dsimp only
    split
    · exact ih
    · rename_i h
      rw [List.pairwise_cons]
      refine ⟨?_,ih⟩
      intro b hb he
      exact h ⟨b,hb,he⟩

def computeBasis (compiler : CompilerInput) : List Perm := dedupIso (basisListRaw compiler)

theorem basis_sound (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (compiler : CompilerInput) (P : Perm) (h : P∈computeBasis compiler) :
    Minimal (Torus Av231) P :=
  raw_basis_sound basis sep compiler P (dedup_sub _ P h)

theorem basis_complete (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (tree : Tree231Input) (compiler : CompilerInput) {P : Perm}
    (h : Minimal (Torus Av231) P) :
    ∃ Q∈computeBasis compiler, Equivalent P Q := by
  obtain ⟨Q,hQ,he⟩ := raw_basis_complete basis sep tree compiler h
  obtain ⟨R,hR,he'⟩ := dedup_cover _ Q hQ
  exact ⟨R,hR,equiv_trans he he'⟩

theorem minimal_below {C : Set Perm} {P : Perm} (hP : P∉C) :
    ∃ Q : Perm, Minimal C Q ∧ Contains Q P := by
  classical
  let S : ℕ → Prop := fun n => ∃ Q : Perm, Q.1=n ∧ Q∉C ∧ Contains Q P
  have hex : ∃ n, S n := ⟨P.1,P,rfl,hP,contains_refl P⟩
  obtain ⟨Q,hQ,hout,hQP⟩ := Nat.find_spec hex
  refine ⟨Q,⟨hout,?_⟩,hQP⟩
  intro R hR hRQ
  by_contra! hRout
  have hr : S R.1 := ⟨R,rfl,hRout,contains_trans hRQ hQP⟩
  have hh := Nat.find_min' hex hr
  omega

theorem computeBasis_exact (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (tree : Tree231Input) (compiler : CompilerInput) :
    (computeBasis compiler).Pairwise (fun a b => ¬Equivalent a b) ∧
    (∀ Q∈computeBasis compiler, Minimal (Torus Av231) Q) ∧
    (∀ P, Minimal (Torus Av231) P → ∃ Q∈computeBasis compiler, Equivalent P Q) ∧
    ∀ P, P∈Torus Av231 ↔ ∀ Q∈computeBasis compiler, ¬Contains Q P := by
  have hC : Hereditary (Torus Av231) := close_hereditary av231_hereditary true true
  refine ⟨dedup_distinct _,basis_sound basis sep compiler,fun _ => basis_complete basis sep tree compiler,?_⟩
  intro P
  constructor
  · intro hP Q hQ hcont
    exact (basis_sound basis sep compiler Q hQ).1 (hC hP hcont)
  · intro h
    by_contra! hn
    obtain ⟨Q,hQ,hQP⟩ := minimal_below hn
    obtain ⟨R,hR,he⟩ := basis_complete basis sep tree compiler hQ
    exact h R hR (contains_trans he.2 hQP)

end
end Toric
