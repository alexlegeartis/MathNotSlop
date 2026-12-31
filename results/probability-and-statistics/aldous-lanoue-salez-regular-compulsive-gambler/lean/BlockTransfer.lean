import Score
import Blocks
import Fibres

open Finset
open scoped BigOperators
namespace ALS

variable {B r m N : ℕ}
abbrev BV (B r : ℕ) := Blocks.V B r

/-- An ordered sample of m distinct local vertices. Under uniform initial
ranks its exact law is uniform among these injections. -/
abbrev Pick (m r : ℕ) := Fin m ↪ (Bool×Fin r)

def pickWord (f : Pick m r) : Fin m→Bool := fun i=>(f i).1
def avoid (f : Pick m r) : Prop := ∀ i, (f i).2.val≠0
instance (f : Pick m r) : Decidable (avoid f) := by unfold avoid; infer_instance

/-- The finite clock and rank experiment supplied by the source token law.
The uniform prefix probability is the elementary sampling-without-replacement
law; the only probabilistic race input is the generic independent-race law
of Race.lean. Schedule orientation/completeness and prefix order are explicit. -/
structure BlockExperiment (B r m : ℕ) (R Ω E : Type) [Fintype R] [Fintype Ω] [DecidableEq E] where
  ranks : Law R
  clocks : Law Ω
  key : Keys (BV B r) E
  time : Ω→E→ℕ
  races : IndependentRaces clocks time
  rank : R→BV B r→ℕ
  rank_inj : ∀ a, Function.Injective (rank a)
  schedule : R→Ω→List (BV B r×BV B r)
  schedule_mem : ∀ a ω x y, (x,y)∈schedule a ω ↔ Blocks.Adj x y ∧ rank a x<rank a y
  schedule_sorted : ∀ a ω, (schedule a ω).Pairwise
    (fun e f=>time ω (key.key e.1 e.2)<time ω (key.key f.1 f.2))
  pick : R→Fin B→Pick m r
  pick_ascending : ∀ a i x y, x<y → rank a (i,pick a i x)<rank a (i,pick a i y)
  pick_low : ∀ a i x (z : Bool×Fin r), z∉Set.range (pick a i) →
    rank a (i,pick a i x)<rank a (i,z)
  pick_uniform : ∀ i (f : Pick m r), prob ranks (fun a=>pick a i=f)=1/((2*r).descFactorial m:ℝ)

variable {R Ω E : Type} [Fintype R] [Fintype Ω] [DecidableEq E]

noncomputable def terminal (X : BlockExperiment B r m R Ω E) (a : R) (ω : Ω) : Finset (BV B r) :=
  run univ (X.schedule a ω)

noncomputable def blockCount (X : BlockExperiment B r m R Ω E) (a : R) (ω : Ω) (i : Fin B) : ℕ :=
  ((terminal X a ω).filter (fun v=>v.1=i)).card

noncomputable def density (X : BlockExperiment B r m R Ω E) : ℝ :=
  expectation X.ranks (fun a=>expectation X.clocks (fun ω=>(terminal X a ω).card)) /(2*r*B:ℝ)

/-- If both chosen local labels are nonzero, the switched graph preserves
their complete bipartite adjacency. -/
theorem local_adj {i : Fin B} {x y : Bool×Fin r} (hx : x.2.val≠0)
    (hc : x.1≠y.1) : Blocks.Adj (i,x) (i,y) := by
  obtain ⟨b,k⟩ := x
  obtain ⟨b',j⟩ := y
  cases b <;> cases b' <;> simp_all [Blocks.Adj,Blocks.nbr]

/-- At a nonconnector vertex every neighbour is in the same block and
opposite colour. -/
theorem nonconnector_neighbor {i : Fin B} {x : Bool×Fin r} {v : BV B r}
    (hx : x.2.val≠0) (h : Blocks.Adj (i,x) v) :
    v.1=i ∧ v.2.1≠x.1 := by
  unfold Blocks.Adj at h
  have he : Blocks.nbr (i,x) v.2.2 = (i,!x.1,v.2.2) := by simp [Blocks.nbr,hx]
  rw [← h,he]
  refine ⟨rfl,?_⟩
  cases x.1 <;> simp

/-- Connect the abstract protected-survival proof to the actual block
prefix. Every local edge is present; no vertex outside the selected prefix
can delete one of its members. -/
noncomputable def actualLocal (X : BlockExperiment B r m R Ω E) (a : R) (i : Fin B)
    (hAvoid : avoid (X.pick a i)) : LocalModel m E Ω := by
  let f := X.pick a i
  let u : Fin m→BV B r := fun j=>(i,f j)
  have hu : Function.Injective u := fun x y h=>f.injective (congrArg Prod.snd h)
  let w := pickWord f
  refine localFromSchedule m w u hu X.key X.time univ (fun _=>mem_univ _) (X.schedule a)
    (X.schedule_sorted a) ?_ ?_
  · intro ω x y hxy hc
    exact (X.schedule_mem a ω (u x) (u y)).mpr
      ⟨local_adj (hAvoid x) hc,X.pick_ascending a i x y hxy⟩
  · intro ω e y he hey
    obtain ⟨hadj,hrank⟩ := (X.schedule_mem a ω e.1 e.2).mp he
    rw [hey] at hadj hrank
    have H := nonconnector_neighbor (hAvoid y) (Blocks.sym hadj)
    have hblock : e.1.1=i := H.1
    have heq : e.1=(i,e.1.2) := Prod.ext hblock rfl
    by_cases hr : e.1.2∈Set.range f
    · obtain ⟨x,hx⟩ := hr
      have he1 : e.1=u x := by rw [heq]; exact Prod.ext rfl hx.symm
      rw [he1] at hrank
      have hxy : x<y := by
        by_contra hn
        rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt|heq
        · exact (lt_asymm hrank (X.pick_ascending a i y x hlt)).elim
        · subst x; exact (lt_irrefl _ hrank).elim
      have hcol : w x≠w y := by simpa [w,pickWord,u,f,he1] using H.2
      exact ⟨x,hxy,hcol,he1⟩
    · have hlt := X.pick_low a i y e.1.2 hr
      rw [heq] at hrank
      exact (lt_asymm hlt hrank).elim

theorem actualLocal_word (X : BlockExperiment B r m R Ω E) (a : R) (i : Fin B) (h : avoid (X.pick a i)) :
    (actualLocal X a i h).w=pickWord (X.pick a i) := rfl
theorem actualLocal_time (X : BlockExperiment B r m R Ω E) (a : R) (i : Fin B) (h : avoid (X.pick a i)) :
    (actualLocal X a i h).time=X.time := rfl

theorem local_card_le_block (X : BlockExperiment B r m R Ω E) (a : R) (i : Fin B)
    (h : avoid (X.pick a i)) (ω : Ω) :
    ((actualLocal X a i h).alive ω).card≤blockCount X a ω i := by
  let u : Fin m→BV B r := fun j=>(i,X.pick a i j)
  have hu : Function.Injective u := fun x y h=> (X.pick a i).injective (congrArg Prod.snd h)
  apply Finset.card_le_card_of_injOn u
  · intro j hj
    change u j∈(terminal X a ω).filter (fun v=>v.1=i)
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
  · intro j _ k _ h; exact hu h

theorem conditional_block_lower [NeZero m] (X : BlockExperiment B r m R Ω E)
    (hm : N+16≤m) (a : R) (i : Fin B) :
    (if avoid (X.pick a i) then wordLower N (pickWord (X.pick a i)) else 0) ≤
      expectation X.clocks (fun ω=>(blockCount X a ω i:ℝ)) := by
  classical
  by_cases h : avoid (X.pick a i)
  · rw [if_pos h]
    have he := local_mean_lower (actualLocal X a i h) X.clocks X.races hm
    exact he.trans (exp_mono _ (fun ω=>by exact_mod_cast local_card_le_block X a i h ω))
  · rw [if_neg h]
    exact (exp_const X.clocks 0).symm.le.trans (exp_mono _ (fun ω=>Nat.cast_nonneg _))

theorem sum_block_counts (X : BlockExperiment B r m R Ω E) (a : R) (ω : Ω) :
    ∑ i : Fin B, (blockCount X a ω i:ℝ) = (terminal X a ω).card := by
  classical
  simp only [blockCount,← Finset.sum_boole]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Expectation of a function of the selected prefix equals the uniform
sum over all embeddings, by the primitive uniform-rank sampling law. -/
theorem prefix_expect (X : BlockExperiment B r m R Ω E) (i : Fin B) (f : Pick m r→ℝ) :
    expectation X.ranks (fun a=>f (X.pick a i)) =
      (∑ e : Pick m r, f e)/((2*r).descFactorial m:ℝ) := by
  classical
  have he (a : R) : f (X.pick a i)=∑ e : Pick m r, f e*ind (X.pick a i=e) := by
    simp [ind,Finset.sum_ite_eq',mul_ite]
  simp_rw [he]
  rw [exp_sum]
  simp_rw [exp_mul]
  change (∑ e : Pick m r,f e*prob X.ranks (fun a=>X.pick a i=e))=_
  simp_rw [X.pick_uniform]
  rw [← Finset.sum_mul,div_eq_mul_inv,one_mul]
  rfl

/-- The total expectation adds the local lower bounds by blocks, without
assuming independence between different blocks. -/
theorem block_sum_lower [NeZero m] (X : BlockExperiment B r m R Ω E) (hm : N+16≤m) :
    (B:ℝ)*((∑ e : Pick m r, if avoid e then wordLower N (pickWord e) else 0)/((2*r).descFactorial m:ℝ)) ≤
      expectation X.ranks (fun a=>expectation X.clocks (fun ω=>(terminal X a ω).card)) := by
  classical
  let f : Pick m r→ℝ := fun e=>if avoid e then wordLower N (pickWord e) else 0
  have hi (i : Fin B) :
      expectation X.ranks (fun a=>f (X.pick a i)) ≤
      expectation X.ranks (fun a=>expectation X.clocks (fun ω=>(blockCount X a ω i:ℝ))) :=
    exp_mono _ (fun a=>conditional_block_lower X hm a i)
  have hh := Finset.sum_le_sum (s:=univ) (fun i _=>hi i)
  have hs : (∑ i : Fin B, expectation X.ranks (fun a=>expectation X.clocks (fun ω=>(blockCount X a ω i:ℝ)))) =
      expectation X.ranks (fun a=>expectation X.clocks (fun ω=>(terminal X a ω).card)) := by
    rw [←exp_sum]
    congr 1; funext a
    rw [←exp_sum]
    congr 1; funext ω; exact sum_block_counts X a ω
  rw [hs] at hh
  simp_rw [prefix_expect] at hh
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,f] using hh

end ALS
