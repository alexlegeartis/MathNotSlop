import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Countable.Basic

namespace Mir
open Set

/-- Level n is the original level n+1: words and block multiplicity n+1. -/
abbrev D := Σ n : ℕ, (Fin (n+1) → Bool) × Fin (n+1)
def level (d : D) : ℕ := d.1
abbrev Low (N : ℕ) := Σ n : Fin (N+1), (Fin (n.val+1) → Bool) × Fin (n.val+1)
def inclLow (N : ℕ) (d : Low N) : D := ⟨d.1.val,d.2⟩

theorem finite_low (N : ℕ) : {d : D | level d≤N}.Finite := by
  apply (Set.finite_range (inclLow N)).subset
  intro d hd
  refine ⟨⟨⟨d.1,by exact Nat.lt_succ_of_le hd⟩, d.2⟩,rfl⟩

theorem finite_level (N : ℕ) : {d : D | level d=N}.Finite :=
  (finite_low N).subset (fun d hd ↦ le_of_eq hd)

theorem countable_D : Countable D := inferInstance

def Sparse (S : Set D) : Prop :=
  ∀ d ∈ S, ∀ e ∈ S, level d=level e → d=e

theorem sparse_singleton (d : D) : Sparse ({d}:Set D) := by
  intro x hx y hy _
  simp only [mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

theorem sparse_subset {S T : Set D} (h : Sparse T) (hs : S⊆T) : Sparse S :=
  fun d hd e he hh ↦ h d (hs hd) e (hs he) hh

structure Selector where
  seq : ℕ→D
  mono : StrictMono (level ∘ seq)

theorem Selector.inj (s : Selector) : Function.Injective s.seq := by
  intro a b h
  exact s.mono.injective (congrArg level h)

theorem Selector.sparse (s : Selector) : Sparse (range s.seq) := by
  intro d hd e he h
  obtain ⟨i,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := he
  exact congrArg s.seq (s.mono.injective h)

theorem selector_exists (T : Set D) (hT : T.Infinite) :
    ∃ s : Selector, ∀ n, s.seq n∈T := by
  classical
  have hnext (b : ℕ) : ∃ d ∈ T, b<level d := by
    obtain ⟨d,hd,hb⟩ := hT.exists_notMem_finite (finite_low b)
    exact ⟨d,hd,lt_of_not_ge hb⟩
  let pick : ℕ→D := fun b ↦ (hnext b).choose
  have hmem (b : ℕ) : pick b∈T := (hnext b).choose_spec.1
  have hgt (b : ℕ) : b<level (pick b) := (hnext b).choose_spec.2
  let s : ℕ→D := Nat.rec (pick 0) (fun _ d ↦ pick (level d))
  refine ⟨⟨s,strictMono_nat_of_lt_succ fun n ↦ ?_⟩,?_⟩
  · exact hgt (level (s n))
  · intro n
    cases n with
    | zero => exact hmem 0
    | succ n => exact hmem (level (s n))

def evenSel (s : Selector) : Selector :=
  ⟨fun n ↦ s.seq (2*n),fun a b h ↦ s.mono (by omega)⟩

def oddSel (s : Selector) : Selector :=
  ⟨fun n ↦ s.seq (2*n+1),fun a b h ↦ s.mono (by omega)⟩

theorem even_odd_disjoint (s : Selector) :
    Disjoint (range (evenSel s).seq) (range (oddSel s).seq) := by
  rw [Set.disjoint_left]
  intro d hd he
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := he
  have h : 2*i=2*j+1 := s.inj (hi.trans hj.symm)
  omega

def wordPrefix (t : ℕ→Bool) (n : ℕ) : Fin (n+1)→Bool :=
  fun i ↦ t i.val
def mkD (n : ℕ) (t : ℕ→Bool) (i : Fin (n+1)) : D :=
  ⟨n,(wordPrefix t n,i)⟩

@[simp] theorem level_mkD (n : ℕ) (t : ℕ→Bool) (i : Fin (n+1)) :
    level (mkD n t i)=n := rfl
theorem mkD_index_inj (n : ℕ) (t : ℕ→Bool) :
    Function.Injective (mkD n t) := by
  intro i j h
  have hh : (wordPrefix t n,i)=(wordPrefix t n,j) :=
    sigma_mk_injective (β:=fun n : ℕ ↦ (Fin (n+1)→Bool) × Fin (n+1)) (i:=n) h
  exact congrArg Prod.snd hh

theorem mkD_prefix_eq {t u : ℕ→Bool} {n : ℕ} {i j : Fin (n+1)}
    (h : mkD n t i=mkD n u j) : wordPrefix t n=wordPrefix u n := by
  have hh : (wordPrefix t n,i)=(wordPrefix u n,j) :=
    sigma_mk_injective (β:=fun n : ℕ ↦ (Fin (n+1)→Bool) × Fin (n+1)) (i:=n) h
  exact congrArg Prod.fst hh

def branchSel (t : ℕ→Bool) : Selector :=
  ⟨fun n ↦ mkD n t 0, fun a b h ↦ h⟩

theorem differing_bit {t u : ℕ→Bool} (h : t≠u) :
    ∃ k, t k≠u k := by
  by_contra! h'
  exact h (funext h')

theorem branch_disjoint_tail {t u : ℕ→Bool} (h : t≠u) :
    ∃ N, ∀ n≥N, ∀ (i j : Fin (n+1)), mkD n t i≠mkD n u j := by
  obtain ⟨N,hN⟩ := differing_bit h
  refine ⟨N,?_⟩
  intro n hn i j he
  have hp := mkD_prefix_eq he
  exact hN (congrFun hp ⟨N,Nat.lt_succ_of_le hn⟩)

theorem branches_finite_inter {t u : ℕ→Bool} (h : t≠u) :
    (range (branchSel t).seq ∩ range (branchSel u).seq).Finite := by
  obtain ⟨N,hN⟩ := branch_disjoint_tail h
  apply (finite_low N).subset
  intro d hd
  obtain ⟨i,hi⟩ := hd.1
  obtain ⟨j,hj⟩ := hd.2
  change mkD i t 0=d at hi
  change mkD j u 0=d at hj
  have hlevel : i=j := by
    simpa only [level_mkD] using congrArg level (hi.trans hj.symm)
  subst j
  have hh : i<N := by
    by_contra! hh
    exact hN i hh 0 0 (hi.trans hj.symm)
  change level d≤N
  rw [←hi,level_mkD]
  exact hh.le

end Mir
