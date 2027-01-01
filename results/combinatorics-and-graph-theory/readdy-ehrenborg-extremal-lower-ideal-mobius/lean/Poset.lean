import Profile
import Mathlib.Order.Cover
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable

variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]

-- A finite ranked bounded poset; cover compatibility is explicit and may be
-- supplied from ordinary gradedness. Strict monotonicity suffices for recursion.
structure RankData (P : Type*) [PartialOrder P] [OrderBot P] [OrderTop P] where
  R : ℕ
  ρ : P→ℕ
  strict : StrictMono ρ
  bot : ρ ⊥=0
  top : ρ ⊤=R

lemma rank_le (g : RankData P) (x : P) : g.ρ x≤g.R := g.top ▸ g.strict.monotone le_top
lemma rank_zero_iff (g : RankData P) (x : P) : g.ρ x=0 ↔ x=⊥ := by
  constructor
  · intro hx; by_contra hn
    have H := g.strict (bot_lt_iff_ne_bot.mpr hn)
    rw [g.bot,hx] at H; exact (lt_irrefl _ H)
  · rintro rfl; exact g.bot
lemma rank_top_iff (g : RankData P) (x : P) : g.ρ x=g.R ↔ x=⊤ := by
  constructor
  · intro hx; by_contra hn
    have H := g.strict (lt_top_iff_ne_top.mpr hn)
    rw [g.top,hx] at H; exact (lt_irrefl _ H)
  · rintro rfl; exact g.top

def predecessors (a x : P) : Finset P := Finset.univ.filter fun y=>a≤y ∧ y<x
@[simp] lemma mem_predecessors (a x y : P) : y∈predecessors a x ↔ a≤y ∧ y<x := by simp [predecessors]

-- Autonomous finite incidence recursion; no theorem about the target poset
-- or Möbius function is imported or assumed.
noncomputable def mobiusFrom (g : RankData P) (a x : P) : ℤ :=
  if a=x then 1 else -∑ y∈(predecessors a x).attach,
    have hy : g.ρ y.val<g.ρ x := g.strict ((mem_predecessors a x y.val).mp y.property).2
    mobiusFrom g a y.val
termination_by g.ρ x

lemma mobiusFrom_rec (g : RankData P) (a x : P) : mobiusFrom g a x =
    if a=x then 1 else -∑ y∈predecessors a x,mobiusFrom g a y := by
  rw [mobiusFrom,sum_attach]
lemma mobius_self (g : RankData P) (x : P) : mobiusFrom g x x=1 := by rw [mobiusFrom_rec,if_pos rfl]
lemma mobius_not_le (g : RankData P) {a x : P} (h : ¬a≤x) : mobiusFrom g a x=0 := by
  have hn : a≠x := fun e=>h e.le
  have he : predecessors a x=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hay,hyx⟩:=(mem_predecessors a x y).mp hy
    exact h (hay.trans hyx.le)
  rw [mobiusFrom_rec,if_neg hn,he,sum_empty,neg_zero]

def botMu (g : RankData P) (x : P) : ℤ := mobiusFrom g ⊥ x
@[simp] lemma botMu_bot (g : RankData P) : botMu g ⊥=1 := mobius_self g _
lemma botMu_rec (g : RankData P) (x : P) : botMu g x=
    if x=⊥ then 1 else -∑ y∈Finset.univ.filter (fun y=>y<x),botMu g y := by
  rw [botMu,mobiusFrom_rec]
  simp [predecessors,eq_comm,botMu]

def lowerIdeal (I : Finset P) : Prop := I.Nonempty ∧ ⊤∉I ∧ ∀ x∈I,∀ y≤x,y∈I
lemma ideal_bot {I : Finset P} (hI : lowerIdeal I) : ⊥∈I := by
  obtain ⟨x,hx⟩:=hI.1; exact hI.2.2 x hx ⊥ bot_le
lemma ideal_proper_rank (g : RankData P) {I : Finset P} (hI : lowerIdeal I) {x : P} (hx : x∈I) : g.ρ x<g.R := by
  exact lt_of_le_of_ne (rank_le g x) (fun h=>hI.2.1 ((rank_top_iff g x).mp h ▸ hx))

def prefixIdeal (g : RankData P) (k : ℕ) : Finset P := Finset.univ.filter fun x=>g.ρ x≤k
@[simp] lemma mem_prefix (g : RankData P) (k : ℕ) (x : P) : x∈prefixIdeal g k ↔ g.ρ x≤k := by simp [prefixIdeal]
lemma prefix_ideal (g : RankData P) {k : ℕ} (hk : k<g.R) : lowerIdeal (prefixIdeal g k) := by
  refine ⟨⟨⊥,(mem_prefix g k ⊥).mpr (g.bot ▸ Nat.zero_le _)⟩,?_,?_⟩
  · rw [mem_prefix,g.top]; exact Nat.not_le_of_lt hk
  · intro x hx y hy; exact (mem_prefix g k y).mpr ((g.strict.monotone hy).trans ((mem_prefix g k x).mp hx))

-- Literal Möbius recursion of the induced ideal with one new greatest point.
-- The off-ideal values of m are irrelevant; v is the value at the new top.
def IdealMobiusSpec (I : Finset P) (m : P→ℤ) (v : ℤ) : Prop :=
    (∀ x∈I,m x=if x=⊥ then 1 else -∑ y∈I.filter (fun y=>y<x),m y) ∧
    v = -∑ x∈I,m x

def idealMu (g : RankData P) (I : Finset P) : ℤ := -∑ x∈I,botMu g x
lemma ideal_mu_spec (g : RankData P) {I : Finset P} (hI : lowerIdeal I) : IdealMobiusSpec I (botMu g) (idealMu g I) := by
  refine ⟨?_,rfl⟩
  intro x hx
  have he : Finset.univ.filter (fun y:P=>y<x)=I.filter (fun y=>y<x) := by
    ext y; simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hy=>⟨hI.2.2 x hx y hy.le,hy⟩,And.right⟩
  rw [botMu_rec,he]
lemma ideal_mu_unique (g : RankData P) {I : Finset P} (hI : lowerIdeal I) {m : P→ℤ} {v : ℤ}
    (h : IdealMobiusSpec I m v) : v=idealMu g I := by
  have H := ideal_mu_spec g hI
  have he : ∀ x∈I,m x=botMu g x := by
    suffices hRank : ∀ k (x : P),g.ρ x=k→x∈I→m x=botMu g x from fun x hx=>hRank _ x rfl hx
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hxi
      rw [h.1 x hxi,H.1 x hxi]
      split_ifs with hbot
      · rfl
      · congr 1; apply sum_congr rfl
        intro y hy; obtain ⟨hyi,hyx⟩:=mem_filter.mp hy
        exact ih (g.ρ y) (hx ▸ g.strict hyx) y rfl hyi
  rw [h.2,idealMu]; congr 1
  exact sum_congr rfl he

-- The actual Eulerian condition on every interval.
def Eulerian (g : RankData P) : Prop := ∀ a b : P,a≤b→mobiusFrom g a b=(-1:ℤ)^(g.ρ b-g.ρ a)
lemma eulerian_bottom (g : RankData P) (he : Eulerian g) (x : P) : botMu g x=(-1:ℤ)^g.ρ x := by
  rw [botMu,he ⊥ x bot_le,g.bot,Nat.sub_zero]

end Readdy
