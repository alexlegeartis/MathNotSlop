import Moves
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Card
open Relation Finset
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
def adjacentBy (G : Graph V E) (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, ∃ b : Bool, G.atv (e,b)=x ∧ G.atv (e,!b)=y
structure Circle (G : Graph V E) where
  edges : Finset E
  sites : Finset V
  degree : ∀ v, ((incident G v).filter (fun d => d.1 ∈ edges)).card =
    if v ∈ sites then 2 else 0
  nonempty : sites.Nonempty
  connected : ∀ x ∈ sites, ∀ y ∈ sites, ReflTransGen (adjacentBy G edges) x y
variable {G : Graph V E}
def Circle.cyc (C : Circle G) : Cyc G :=
  ⟨fun e => if e ∈ C.edges then 1 else 0, by
    apply LinearMap.mem_ker.mpr
    ext v
    change (∑ d ∈ incident G v, if d.1 ∈ C.edges then (1:K) else 0) = 0
    rw [←sum_filter,sum_const,C.degree]
    split
    · rw [two_smul,CharTwo.add_self_eq_zero]
    · simp⟩
lemma Circle.site (C : Circle G) (d : Dart E) (hd : d.1 ∈ C.edges) : G.atv d ∈ C.sites := by
  have h : d ∈ (incident G (G.atv d)).filter (fun b => b.1 ∈ C.edges) :=
    mem_filter.mpr ⟨by simp [incident],hd⟩
  have p := card_pos.mpr ⟨d,h⟩
  rw [C.degree] at p
  by_contra hn
  rw [if_neg hn] at p
  exact lt_irrefl _ p
def circleOwner (C : ι → Circle G) (v : V) : Option ι := by
  classical
  exact if h : ∃ i, v ∈ (C i).sites then some h.choose else none
lemma owner_iff (C : ι → Circle G) (hd : Pairwise fun i j => Disjoint (C i).sites (C j).sites)
    (v : V) (i : ι) : circleOwner C v = some i ↔ v ∈ (C i).sites := by
  classical
  unfold circleOwner
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro e; exact e ▸ h.choose_spec
    · intro hi
      by_contra ne
      exact disjoint_left.mp (hd ne) h.choose_spec hi
  · rename_i h
    simp [show v ∉ (C i).sites from fun hi => h ⟨i,hi⟩]
variable [Nonempty E]
lemma choosePair (C : ι → Circle G)
    (hd : Pairwise fun i j => Disjoint (C i).sites (C j).sites) (v : V) :
    ∃ a b : Dart E, ∀ i, circleOwner C v=some i →
       a≠b ∧ G.atv a=v ∧ G.atv b=v ∧
       (∀ d : Dart E, G.atv d=v → (d.1 ∈ (C i).edges ↔ d=a ∨ d=b)) := by
  cases h : circleOwner C v with
  | none => exact ⟨(Classical.arbitrary E,true),(Classical.arbitrary E,false),by simp⟩
  | some i =>
    have hc := (C i).degree v
    rw [if_pos ((owner_iff C hd v i).mp h)] at hc
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
    have em (d : Dart E) : (G.atv d=v ∧ d.1 ∈ (C i).edges) ↔ d=a ∨ d=b := by
      have q := Finset.ext_iff.mp he d
      simpa [incident] using q
    refine ⟨a,b,?_⟩
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨hab,((em a).mpr (Or.inl rfl)).1,((em b).mpr (Or.inr rfl)).1,
      fun d e => by simpa only [e,true_and] using em d⟩
def circleMarks (C : ι → Circle G)
    (hd : Pairwise fun i j => Disjoint (C i).sites (C j).sites) : Marks G ι := by
  classical
  choose a b h using choosePair C hd
  refine ⟨fun i => (C i).cyc,circleOwner C,a,b,fun v i e => (h v i e).1,
    fun v i e => (h v i e).2.1,fun v i e => (h v i e).2.2.1,?_⟩
  intro d i
  have e : d.1 ∈ (C i).edges ↔ circleOwner C (G.atv d) = some i ∧
      (d=a (G.atv d) ∨ d=b (G.atv d)) := by
    constructor
    · intro he
      have ho := (owner_iff C hd _ i).mpr ((C i).site d he)
      exact ⟨ho,((h _ i ho).2.2.2 d rfl).mp he⟩
    · rintro ⟨ho,he⟩
      exact ((h _ i ho).2.2.2 d rfl).mpr he
  simp only [ell_apply,Circle.cyc,e]
end
end Interp
