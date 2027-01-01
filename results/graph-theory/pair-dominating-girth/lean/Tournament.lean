import Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace PDG
open Finset

def Tournament {V:Type} (R:V→V→Prop):Prop:=
  Oriented R ∧ ∀ x y,x≠y→R x y∨R y x

lemma Tournament.loopless {V:Type} {R:V→V→Prop} (H:Tournament R):Loopless R:=by
  intro u hu
  exact H.1 u u hu hu

def complete {V:Type} [LT V] (R:V→V→Prop) (x y:V):Prop:=
  R x y ∨ (x<y∧¬ R y x)

lemma complete_tournament {V:Type} [LinearOrder V] {R:V→V→Prop}
    (H:Oriented R):Tournament (complete R):=by
  constructor
  · intro x y A B
    rcases A with A|⟨A,C⟩ <;> rcases B with B|⟨B,D⟩
    · exact H x y A B
    · exact D A
    · exact C B
    · exact (lt_asymm A B)
  · intro x y h
    by_cases A:R x y
    · exact Or.inl (Or.inl A)
    · by_cases B:R y x
      · exact Or.inr (Or.inl B)
      · rcases lt_or_gt_of_ne h with C|C
        · exact Or.inl (Or.inr ⟨C,B⟩)
        · exact Or.inr (Or.inr ⟨C,A⟩)

noncomputable def ins {V:Type} (R:V→V→Prop) (S:Finset V) (x:V):Finset V:=by
  classical
  exact S.filter (fun y=>R y x)
noncomputable def outs {V:Type} (R:V→V→Prop) (S:Finset V) (x:V):Finset V:=by
  classical
  exact S.filter (R x)

@[simp] lemma mem_ins {V:Type} {R:V→V→Prop} {S:Finset V} {x y:V}:
    y∈ins R S x↔y∈S∧R y x:=by classical simp [ins]
@[simp] lemma mem_outs {V:Type} {R:V→V→Prop} {S:Finset V} {x y:V}:
    y∈outs R S x↔y∈S∧R x y:=by classical simp [outs]

lemma degree_split {V:Type} {R:V→V→Prop} (H:Tournament R) (S:Finset V) {v:V}
    (hv:v∈S):(ins R S v).card+(outs R S v).card+1=S.card:=by
  classical
  have dis:Disjoint (ins R S v) (outs R S v):=Finset.disjoint_left.mpr (by
    intro x h₁ h₂
    exact H.1 x v (mem_ins.mp h₁).2 (mem_outs.mp h₂).2)
  have U:ins R S v∪outs R S v=S.erase v:=by
    ext x
    simp only [Finset.mem_union,mem_ins,mem_outs,Finset.mem_erase]
    constructor
    · intro A
      rcases A with ⟨h,E⟩|⟨h,E⟩
      · exact ⟨fun hEq=>H.loopless v (hEq ▸ E),h⟩
      · exact ⟨fun hEq=>H.loopless v (hEq ▸ E),h⟩
    · intro ⟨hne,hx⟩
      rcases H.2 x v hne with A|B
      · exact Or.inl ⟨hx,A⟩
      · exact Or.inr ⟨hx,B⟩
  have E: (ins R S v).card+(outs R S v).card=S.card-1:=by
    rw [←Finset.card_union_of_disjoint dis,U,Finset.card_erase_of_mem hv]
  have pos:0<S.card:=Finset.card_pos.mpr ⟨v,hv⟩
  omega

lemma degree_sums {V:Type} {R:V→V→Prop} (S:Finset V):
    (∑v∈S,(ins R S v).card)=(∑v∈S,(outs R S v).card):=by
  classical
  calc
    _=∑v∈S,∑w∈S,if R w v then 1 else 0:=by simp [ins]
    _=∑w∈S,∑v∈S,if R w v then 1 else 0:=Finset.sum_comm
    _=_:=by simp [outs]

/-- The greedy tournament step: some vertex leaves strictly less than half
of the current vertices undominated. -/
theorem choose_small_indegree {V:Type} {R:V→V→Prop} (H:Tournament R)
    (S:Finset V) (hs:S.Nonempty):∃ v∈S,2*(ins R S v).card<S.card:=by
  classical
  by_contra! C
  have L:∑v∈S,S.card≤∑v∈S,2*(ins R S v).card:=Finset.sum_le_sum C
  have E:∑v∈S,((ins R S v).card+(outs R S v).card+1)=∑v∈S,S.card:=
    Finset.sum_congr rfl (fun v hv=>degree_split H S hv)
  simp only [Finset.sum_add_distrib,←degree_sums (R:=R) S,Finset.sum_const,
    nsmul_eq_mul,mul_one] at E
  rw [←Finset.mul_sum] at L
  simp only [Finset.sum_const,nsmul_eq_mul] at L
  have hp:=Finset.card_pos.mpr hs
  rw [←E] at L
  let d:ℕ:=∑v∈S,(ins R S v).card
  have L':d+d+S.card≤2*d:=L
  rw [two_mul] at L'
  exact (not_le_of_gt (Nat.lt_add_of_pos_right hp)) L'

def Dominates {V:Type} (R:V→V→Prop) (S D:Finset V):Prop:=
  D⊆S ∧ ∀x∈S,x∉D→∃v∈D,R v x

lemma dominates_empty {V:Type} {R:V→V→Prop}:Dominates R ∅ ∅:=by simp [Dominates]

lemma extend_dom {V:Type} [DecidableEq V] {R:V→V→Prop} (H:Tournament R)
    {S D:Finset V} {v:V} (hv:v∈S) (HD:Dominates R (ins R S v) D):
    Dominates R S (insert v D):=by
  classical
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hv
    · exact (mem_ins.mp (HD.1 hx)).1
  · intro x hx Hx
    have Hne:x≠v:=fun he=>Hx (Finset.mem_insert.mpr (Or.inl he))
    have hnot:x∉D:=fun h=>Hx (Finset.mem_insert.mpr (Or.inr h))
    rcases H.2 v x Hne.symm with A|B
    · exact ⟨v,Finset.mem_insert_self _ _,A⟩
    · obtain ⟨u,hu,huv⟩:=HD.2 x (mem_ins.mpr ⟨hx,B⟩) hnot
      exact ⟨u,Finset.mem_insert_of_mem hu,huv⟩

/-- Greedy induction, strict form (including t=0). -/
lemma small_dom_strict {V:Type} {R:V→V→Prop} (H:Tournament R) (t:ℕ):
    ∀S:Finset V,S.card<2^t→∃D:Finset V,D.card≤t∧Dominates R S D:=by
  classical
  induction t with
  | zero=>
    intro S hs
    have E:S=∅:=Finset.card_eq_zero.mp (by simpa using hs)
    subst S
    exact ⟨∅,by simp,dominates_empty⟩
  | succ t ih=>
    intro S hs
    by_cases he:S.Nonempty
    · obtain ⟨v,hv,hd⟩:=choose_small_indegree H S he
      have B:(ins R S v).card<2^t:=by rw [Nat.pow_succ] at hs;omega
      obtain ⟨D,hD,HD⟩:=ih _ B
      exact ⟨insert v D, (Finset.card_insert_le _ _).trans (by omega),extend_dom H hv HD⟩
    · have E:S=∅:=Finset.not_nonempty_iff_eq_empty.mp he
      subst S
      exact ⟨∅,by simp,dominates_empty⟩

/-- A tournament on at most 2^t vertices, t>0, has a dominating set of
at most t vertices, with the exact nonstrict endpoint. -/
theorem small_dom_tournament {V:Type} {R:V→V→Prop} (H:Tournament R)
    (t:ℕ) (ht:0<t) (S:Finset V) (hs:S.card≤2^t):
    ∃D:Finset V,D.card≤t∧Dominates R S D:=by
  classical
  by_cases he:S.Nonempty
  · obtain ⟨v,hv,hd⟩:=choose_small_indegree H S he
    have A:t=(t-1).succ:=by omega
    have B:(ins R S v).card<2^(t-1):=by
      have Q:S.card≤2^(t-1)*2:=by
        rw [←Nat.pow_succ,←A]
        exact hs
      omega
    obtain ⟨D,hD,HD⟩:=small_dom_strict H (t-1) _ B
    exact ⟨insert v D,(Finset.card_insert_le _ _).trans (by omega),extend_dom H hv HD⟩
  · have E:S=∅:=Finset.not_nonempty_iff_eq_empty.mp he
    subst S
    exact ⟨∅,by simp,dominates_empty⟩

end PDG
