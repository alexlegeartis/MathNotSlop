import Elimination
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

open Finset
namespace ALS
namespace TokenBridge
variable {V:Type} [DecidableEq V] [Fintype V]
abbrev State (V:Type) := V→Finset ℕ

def initial (rank:V→ℕ) : State V := fun x=>{rank x}
def alive (S:State V) : Finset V := univ.filter (fun x=>(S x).Nonempty)

/-- In every solvent pile its original token remains the minimum. -/
def invariant (rank:V→ℕ) (S:State V) : Prop :=
  ∀ x,(S x).Nonempty → rank x∈S x ∧ ∀ z∈S x,rank x≤z

theorem initial_inv (rank:V→ℕ) : invariant rank (initial rank) := by
  intro x hx
  simp [initial]

theorem initial_alive (rank:V→ℕ) : alive (initial rank)=univ := by
  ext x
  simp [alive,initial]

theorem min_eq (rank:V→ℕ) (S:State V) (h:invariant rank S) (x:V) (hx:(S x).Nonempty) :
    (S x).min' hx=rank x := by
  exact le_antisymm (Finset.min'_le _ _ (h x hx).1) (Finset.le_min' _ hx _ (h x hx).2)

def merge (S:State V) (a b:V) : State V := fun x=>
  if x=a then S a∪S b else if x=b then ∅ else S x

theorem merge_inv (rank:V→ℕ) (S:State V) (h:invariant rank S)
    {a b:V} (horder:rank a<rank b) (ha:(S a).Nonempty) (hb:(S b).Nonempty) :
    invariant rank (merge S a b) := by
  intro x hx
  by_cases hxa : x=a
  · subst x
    simp only [merge,if_true]
    refine ⟨mem_union.mpr (Or.inl (h a ha).1),?_⟩
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (h a ha).2 _ hz
    · exact horder.le.trans ((h b hb).2 _ hz)
  · by_cases hxb : x=b
    · subst x
      simp [merge,hxa] at hx
    · simpa only [merge,hxa,hxb,if_false] using h x (by simpa only [merge,hxa,hxb,if_false] using hx)

theorem merge_alive (S:State V) {a b:V} (hne:a≠b) (ha:(S a).Nonempty) :
    alive (merge S a b)=(alive S).erase b := by
  ext x
  simp only [alive,mem_filter,mem_univ,true_and,mem_erase]
  by_cases hxa : x=a
  · subst x
    have hu : (S a∪S b).Nonempty := ha.mono subset_union_left
    simp [merge,ha,hne,hu]
  · by_cases hxb : x=b
    · subst x; simp [merge,hxa]
    · simp [merge,hxa,hxb]

/-- The actual token meeting: the owner of the smaller minimum takes both
piles. The source theorem identifies pile sizes with the ordinary CG law. -/
def meet (S:State V) (e:V×V) : State V :=
  if h:(S e.1).Nonempty ∧ (S e.2).Nonempty then
    if (S e.1).min' h.1 < (S e.2).min' h.2 then merge S e.1 e.2 else merge S e.2 e.1
  else S

theorem oriented_meet (rank:V→ℕ) (S:State V) (h:invariant rank S) (e:V×V)
    (he:rank e.1<rank e.2) :
    invariant rank (meet S e) ∧ alive (meet S e)=step (alive S) e := by
  have hne : e.1≠e.2 := fun hh=>(lt_irrefl _ (hh ▸ he))
  by_cases hboth : (S e.1).Nonempty ∧ (S e.2).Nonempty
  · unfold meet
    rw [dif_pos hboth]
    rw [min_eq rank S h e.1 hboth.1,min_eq rank S h e.2 hboth.2,if_pos he]
    refine ⟨merge_inv rank S h he hboth.1 hboth.2,?_⟩
    rw [merge_alive S hne hboth.1]
    simp [step,alive,hboth.1]
  · unfold meet
    rw [dif_neg hboth]
    refine ⟨h,?_⟩
    by_cases h1 : (S e.1).Nonempty
    · have h2 : ¬(S e.2).Nonempty := fun hh=>hboth ⟨h1,hh⟩
      have hm : e.2∉alive S := by simp [alive,h2]
      simp [step,alive,h1,Finset.erase_eq_of_notMem hm,h2]
    · simp [step,alive,h1]

def tokenRun (S:State V) (L:List (V×V)) : State V := L.foldl meet S

theorem token_run (rank:V→ℕ) (S:State V) (h:invariant rank S)
    (L:List (V×V)) (hor:∀ e∈L,rank e.1<rank e.2) :
    invariant rank (tokenRun S L) ∧ alive (tokenRun S L)=run (alive S) L := by
  induction L generalizing S with
  | nil => exact ⟨h,rfl⟩
  | cons e L ih =>
    obtain ⟨hi,ha⟩ := oriented_meet rank S h e (hor e (by simp))
    specialize ih (meet S e) hi (fun f hf=>hor f (by simp [hf]))
    change invariant rank (tokenRun (meet S e) L) ∧
      alive (tokenRun (meet S e) L)=run (step (alive S) e) L
    rw [← ha]
    exact ih

theorem initial_run (rank:V→ℕ) (L:List (V×V)) (hor:∀ e∈L,rank e.1<rank e.2) :
    alive (tokenRun (initial rank) L)=run univ L := by
  have h := (token_run rank (initial rank) (initial_inv rank) L hor).2
  rw [initial_alive] at h
  exact h

theorem step_dead (s:Finset V) (e:V×V) : ¬(e.1∈step s e ∧ e.2∈step s e) := by
  intro h
  exact (winner_deletes (step_subset s e h.1)) h.2

theorem edge_used (s:Finset V) (L:List (V×V)) (e:V×V) (he:e∈L) :
    ¬(e.1∈run s L ∧ e.2∈run s L) := by
  obtain ⟨A,B,hAB⟩ := List.append_of_mem he
  rw [hAB,run_append,run_cons]
  intro h
  exact step_dead _ _ ⟨run_subset _ _ h.1,run_subset _ _ h.2⟩

theorem repeat_ignored (s:Finset V) (A B:List (V×V)) (e:V×V) (he:e∈A) :
    run s (A++e::B)=run s (A++B) := by
  rw [run_append,run_append,run_cons]
  have h := edge_used s A e he
  have eq : step (run s A) e=run s A := by
    unfold step
    split
    · rename_i hwin
      exact Finset.erase_eq_of_notMem (fun hlose=>h ⟨hwin,hlose⟩)
    · rfl
  rw [eq]

end TokenBridge
end ALS
