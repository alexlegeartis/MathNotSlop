module
public import Minimum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

section Ordered
variable [LinearOrder V] [DecidableRel G.Adj]

/-- At each step scan the neighbors other than the previous vertex.
The graph is finite and ordered; choosing the least is deterministic. -/
def nextVertex (a b : V) : Option V :=
  let T := (univ : Finset V).filter fun c=>G.Adj b c ∧ c≠a
  if h : T.Nonempty then some (T.min' h) else none

def extendSet (a b : V) : ℕ → Finset V
  | 0 => ∅
  | n+1 => match nextVertex G a b with
    | none => ∅
    | some c => insert c (extendSet b c n)

end Ordered
end HubEq

namespace HubEq
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem next_exact {C : Finset V} (L : LineOrder G C)
    (hinside : ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C)
    {a b c : V} (ha : a∈C) (hb : b∈C) (hc : c∈C)
    (hab : L.rank a+1=L.rank b) (hbc : L.rank b+1=L.rank c) :
    nextVertex G a b=some c := by
  let T := (univ:Finset V).filter fun x=>G.Adj b x ∧ x≠a
  have heq : T={c} := by
    ext x
    simp only [T,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨e,hne⟩
      have hx := hinside b hb (by omega) (by have := L.bounded c hc; omega) x e
      rcases (L.adj b hb x hx).mp e with he|he
      · exact L.inj x hx c hc (by omega)
      · exact False.elim (hne (L.inj x hx a ha (by omega)))
    · intro he
      subst x
      exact ⟨(L.adj b hb c hc).mpr (Or.inl hbc),fun hn=>by rw [hn] at hbc; omega⟩
  unfold nextVertex
  change (if h : T.Nonempty then some (T.min' h) else none)=some c
  rw [heq]
  simp

theorem extend_mem {C : Finset V} (L : LineOrder G C)
    (hinside : ∀ x∈C, 0<L.rank x → L.rank x+1<C.card → ∀ y, G.Adj x y → y∈C) :
    ∀ n : ℕ, ∀ a∈C, ∀ b∈C, L.rank a+1=L.rank b → L.rank b+n<C.card →
      ∀ x, x∈extendSet G a b n ↔ x∈C ∧ L.rank b<L.rank x ∧ L.rank x≤L.rank b+n := by
  intro n
  induction n with
  | zero =>
    intro a ha b hb hab hn x
    simp only [extendSet,notMem_empty,false_iff,Nat.add_zero,not_and]
    omega
  | succ n ih =>
    intro a ha b hb hab hn x
    obtain ⟨c,hc,hcR⟩ := L.onto (L.rank b+1) (by omega)
    rw [extendSet,next_exact L hinside ha hb hc hab hcR.symm,mem_insert,
      ih b hb c hc hcR.symm (by omega)]
    constructor
    · rintro (rfl | hh)
      · exact ⟨hc,by omega,by omega⟩
      · exact ⟨hh.1,by omega,by omega⟩
    · rintro ⟨hx,hlo,hhi⟩
      by_cases he : L.rank x=L.rank c
      · exact Or.inl (L.inj x hx c hc he)
      · exact Or.inr ⟨hx,by omega,by omega⟩

/-- Two directed starting vertices and a requested size (n+1).
Singletons use the first vertex only. -/
def codeSet (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (n : ℕ) : Finset V :=
  match n with
  | 0 => {a}
  | k+1 => insert a (insert b (extendSet G a b k))

theorem thread_code_exists {C : Finset V} (h : Thread G C) :
    ∃ a b : V, ∃ n < Fintype.card V, codeSet G a b n=C := by
  obtain ⟨L,hinside⟩ := h
  have hp := card_pos.mpr L.nonempty
  have hc := card_le_univ C
  obtain ⟨a,ha,haR⟩ := L.onto 0 hp
  by_cases hsingle : C.card=1
  · have hs : C={a} := eq_singleton_of_small ha (by omega)
    exact ⟨a,a,0,by omega,by simp [codeSet,hs]⟩
  obtain ⟨b,hb,hbR⟩ := L.onto 1 (by omega)
  let k := C.card-2
  refine ⟨a,b,k+1,by dsimp [k]; omega,?_⟩
  rw [codeSet]
  ext x
  simp only [mem_insert]
  rw [extend_mem L hinside k a ha b hb (by omega) (by dsimp [k]; omega)]
  constructor
  · rintro (rfl | rfl | h)
    · exact ha
    · exact hb
    · exact h.1
  · intro hx
    by_cases h0 : L.rank x=0
    · exact Or.inl (L.inj x hx a ha (h0.trans haR.symm))
    by_cases h1 : L.rank x=1
    · exact Or.inr (Or.inl (L.inj x hx b hb (h1.trans hbR.symm)))
    exact Or.inr (Or.inr ⟨hx,by omega,by dsimp [k]; have := L.bounded x hx; omega⟩)

def threadCandidates (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  ((univ : Finset V) ×ˢ ((univ : Finset V) ×ˢ range (Fintype.card V))).image
    (fun p => codeSet G p.1 p.2.1 p.2.2)

theorem thread_in_candidates {C : Finset V} (h : Thread G C) :
    C∈threadCandidates G := by
  obtain ⟨a,b,n,hn,hcode⟩ := thread_code_exists h
  exact mem_image.mpr ⟨(a,b,n),by simp [hn],hcode⟩

theorem thread_candidates_card : (threadCandidates G).card≤(Fintype.card V)^3 := by
  unfold threadCandidates
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_univ]
  simp [pow_succ,Nat.mul_assoc]

end HubEq
