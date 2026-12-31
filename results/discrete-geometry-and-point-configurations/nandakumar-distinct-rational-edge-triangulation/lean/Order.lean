import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Nandakumar
noncomputable section
open Set
local instance (p : Prop) : Decidable p := Classical.propDecidable p
abbrev V := ℤ × ℤ
def Q (v : V) : ℤ := v.1^2+v.1*v.2+v.2^2
lemma Q_nonneg (v : V) : 0≤Q v := by
  unfold Q; nlinarith [sq_nonneg (v.1+v.2),sq_nonneg v.1,sq_nonneg v.2]
lemma Q_bound (v : V) : v.1^2+v.2^2≤2*Q v := by
  unfold Q; nlinarith [sq_nonneg (v.1+v.2)]
def before (u v : V) : Prop :=
  Q u < Q v ∨ Q u=Q v ∧ Encodable.encode u < Encodable.encode v
lemma before_q {u v : V} (h : before u v) : Q u≤Q v := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  · exact h.le
lemma before_irrefl (v : V) : ¬before v v := by simp [before]
lemma before_trans {u v w : V} (h1 : before u v) (h2 : before v w) : before u w := by
  rcases h1 with h1|⟨e1,h1⟩ <;> rcases h2 with h2|⟨e2,h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_le e2.le)
  · exact Or.inl (e1.le.trans_lt h2)
  · exact Or.inr ⟨e1.trans e2,h1.trans h2⟩
lemma before_total {u v : V} (h : u≠v) : before u v ∨ before v u := by
  rcases lt_trichotomy (Q u) (Q v) with hh|hh|hh
  · exact Or.inl (Or.inl hh)
  · rcases lt_trichotomy (Encodable.encode u) (Encodable.encode v) with he|he|he
    · exact Or.inl (Or.inr ⟨hh,he⟩)
    · exact False.elim (h (Encodable.encode_injective he))
    · exact Or.inr (Or.inr ⟨hh.symm,he⟩)
  · exact Or.inr (Or.inl hh)
lemma before_asymm {u v : V} (h : before u v) : ¬before v u :=
  fun h' => before_irrefl u (before_trans h h')
def predSet (v : V) : Set V := {u | before u v}
lemma pred_finite (v : V) : (predSet v).Finite := by
  let B := 2*Q v+1
  have H (u : V) (hu : before u v) : u∈Icc (-B) B ×ˢ Icc (-B) B := by
    have Hq := before_q hu
    have H := Q_bound u
    have i2 : u.1^2≤2*Q v := by nlinarith [sq_nonneg u.2]
    have j2 : u.2^2≤2*Q v := by nlinarith [sq_nonneg u.1]
    constructor <;> constructor <;> dsimp [B]
    · nlinarith [sq_nonneg (u.1+1),sq_nonneg u.1]
    · nlinarith [sq_nonneg (u.1-1),sq_nonneg u.1]
    · nlinarith [sq_nonneg (u.2+1),sq_nonneg u.2]
    · nlinarith [sq_nonneg (u.2-1),sq_nonneg u.2]
  let A : Finset ℤ := Finset.Icc (-B) B
  apply ((A.product A).finite_toSet).subset
  intro u hu
  have HH := H u hu
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 HH.1,Finset.mem_Icc.2 HH.2⟩
def predecessors (v : V) : Finset V := (pred_finite v).toFinset
@[simp] lemma mem_predecessors (u v : V) : u∈predecessors v ↔ before u v := by
  simp [predecessors,predSet]
def rank (v : V) := (predecessors v).card
lemma rank_lt {u v : V} (h : before u v) : rank u<rank v := by
  apply Finset.card_lt_card
  have hsub : predecessors u ⊆ predecessors v := by
    intro w hw; exact (mem_predecessors w v).2 (before_trans ((mem_predecessors w u).1 hw) h)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro he
  have hm := (mem_predecessors u v).2 h
  rw [← he] at hm
  exact before_irrefl u ((mem_predecessors u u).1 hm)
lemma before_wf : WellFounded before := (measure rank).wf.mono (fun _ _ h => rank_lt h)

def e1 : V := (1,0)
def e2 : V := (0,1)
def e3 : V := (1,-1)
def pairN (v w : V) : Finset V := {v+w,v-w}
def neighbors (v : V) : Finset V := pairN v e1 ∪ pairN v e2 ∪ pairN v e3
def Adj (u v : V) := u∈neighbors v
lemma adj_cases {u v : V} : Adj u v ↔
    (u=v+e1 ∨ u=v-e1) ∨ (u=v+e2 ∨ u=v-e2) ∨ (u=v+e3 ∨ u=v-e3) := by
  simp [Adj,neighbors,pairN,or_assoc,or_comm,or_left_comm]
lemma adj_symm {u v : V} (h : Adj u v) : Adj v u := by
  rw [adj_cases] at h ⊢
  rcases h with (h|h)|(h|h)|(h|h) <;> subst u
  · exact Or.inl (Or.inr (by simp))
  · exact Or.inl (Or.inl (by simp))
  · exact Or.inr (Or.inl (Or.inr (by simp)))
  · exact Or.inr (Or.inl (Or.inl (by simp)))
  · exact Or.inr (Or.inr (Or.inr (by simp)))
  · exact Or.inr (Or.inr (Or.inl (by simp)))
lemma adj_ne {u v : V} (h : Adj u v) : u≠v := by
  rw [adj_cases] at h
  rcases h with (h|h)|(h|h)|(h|h) <;> subst u <;>
    intro he
  all_goals
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp [e1,e2,e3] at h1 h2
lemma Q_opposites (v w : V) : Q (v+w)+Q (v-w)=2*Q v+2*Q w := by
  simp [Q]; ring
lemma pair_before_impossible (v w : V) (hw : Q w=1) :
    ¬(before (v+w) v ∧ before (v-w) v) := by
  rintro ⟨h1,h2⟩
  have he := Q_opposites v w
  rw [hw] at he
  linarith [before_q h1,before_q h2]
def previousNeighbors (v : V) := (neighbors v).filter (fun u => before u v)
@[simp] lemma mem_previousNeighbors (u v : V) : u∈previousNeighbors v ↔ Adj u v ∧ before u v := by
  simp [previousNeighbors,Adj]
lemma pair_card (v w : V) (hw : Q w=1) :
    ((pairN v w).filter (fun u=>before u v)).card≤1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp [pairN] at ha hb
  rcases ha with ⟨ha,hpa⟩; rcases hb with ⟨hb,hpb⟩
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · rfl
  · exact False.elim (pair_before_impossible v w hw ⟨hpa,hpb⟩)
  · exact False.elim (pair_before_impossible v w hw ⟨hpb,hpa⟩)
  · rfl
lemma previous_card (v : V) : (previousNeighbors v).card≤3 := by
  unfold previousNeighbors neighbors
  rw [Finset.filter_union,Finset.filter_union]
  have h1 := pair_card v e1 (by norm_num [Q,e1])
  have h2 := pair_card v e2 (by norm_num [Q,e2])
  have h3 := pair_card v e3 (by norm_num [Q,e3])
  have H1 := Finset.card_union_le ((pairN v e1).filter (fun u=>before u v)) ((pairN v e2).filter (fun u=>before u v))
  have H2 := Finset.card_union_le (((pairN v e1).filter (fun u=>before u v)) ∪ ((pairN v e2).filter (fun u=>before u v))) ((pairN v e3).filter (fun u=>before u v))
  omega
end
end Nandakumar
#print axioms Nandakumar.before_wf
#print axioms Nandakumar.previous_card
