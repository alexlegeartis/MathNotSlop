import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Ring.Defs

open Finset
namespace ALS

variable {V : Type*} [DecidableEq V]

/-- Orient every meeting from smaller initial token to larger. This order
never changes; if its winner is present it deletes its loser. -/
def step (s : Finset V) (e : V×V) : Finset V :=
  if e.1 ∈ s then s.erase e.2 else s

def run (s : Finset V) (L : List (V×V)) : Finset V := L.foldl step s

@[simp] theorem run_nil (s : Finset V) : run s [] = s := rfl
@[simp] theorem run_cons (s : Finset V) (e : V×V) (L : List (V×V)) :
    run s (e::L) = run (step s e) L := rfl

theorem run_append (s : Finset V) (A B : List (V×V)) :
    run s (A++B)=run (run s A) B := by simp [run,List.foldl_append]

theorem step_subset (s : Finset V) (e : V×V) : step s e ⊆ s := by
  unfold step; split <;> simp [Finset.erase_subset]

theorem run_subset (s : Finset V) (L : List (V×V)) : run s L ⊆ s := by
  induction L generalizing s with
  | nil => exact fun _ h=>h
  | cons e L ih => exact (ih (step s e)).trans (step_subset s e)

theorem final_in_prefix {s : Finset V} {A B : List (V×V)} {x : V} (h : x∈run s (A++B)) :
    x∈run s A := by rw [run_append] at h; exact run_subset _ _ h

theorem step_ne_loser {s : Finset V} {e : V×V} {x : V} (hx : x∈s) (hn : x≠e.2) :
    x∈step s e := by
  unfold step; split
  · exact mem_erase.mpr ⟨hn,hx⟩
  · exact hx

theorem winner_deletes {s : Finset V} {e : V×V} (h : e.1∈s) : e.2∉step s e := by
  simp [step,h]

theorem run_survives_no_loser {s : Finset V} {L : List (V×V)} {x : V}
    (hx : x∈s) (hn : ∀ e∈L, x≠e.2) : x∈run s L := by
  induction L generalizing s with
  | nil => exact hx
  | cons e L ih =>
    exact ih (step_ne_loser hx (hn e (by simp))) (fun f hf=>hn f (by simp [hf]))

/-- Any death has a first deleting meeting with its winner present. -/
theorem lost_cause {s : Finset V} {L : List (V×V)} {x : V} (hxs : x∈s) (hdead : x∉run s L) :
    ∃ (A B : List (V×V)) (e : V×V), L=A++e::B ∧ e.2=x ∧ e.1∈run s A := by
  induction L generalizing s with
  | nil => exact (hdead hxs).elim
  | cons e L ih =>
    by_cases h : x∈step s e
    · obtain ⟨A,B,f,hAB,hf,hw⟩ := ih h hdead
      exact ⟨e::A,B,f,by simp [hAB],hf,hw⟩
    · refine ⟨[],L,e,by simp,?_,?_⟩
      · by_contra hn
        exact h (step_ne_loser hxs (Ne.symm hn))
      · by_contra hn
        have hne : e.1∉s := by simpa using hn
        exact h (by simpa [step,hne] using hxs)

/-- Meetings entirely in U suffice if no exterior winner can delete a vertex
of U. This is pathwise autonomy, not a probabilistic independence claim. -/
theorem step_restrict (s U : Finset V) (e : V×V) (h : e.2∈U → e.1∈U) :
    step s e ∩ U =
      if e.1∈U ∧ e.2∈U then step (s∩U) e else s∩U := by
  ext x
  by_cases h1 : e.1∈U <;> by_cases h2 : e.2∈U <;> by_cases hs : e.1∈s <;>
    by_cases hx : x=e.2 <;> simp_all [step,Finset.mem_inter,Finset.mem_erase]

theorem autonomy (s U : Finset V) (L : List (V×V))
    (h : ∀ e∈L, e.2∈U → e.1∈U) :
    run s L ∩ U =
      run (s∩U) (L.filter (fun e=>decide (e.1∈U ∧ e.2∈U))) := by
  induction L generalizing s with
  | nil => simp
  | cons e L ih =>
    rw [run_cons,ih (step s e) (fun f hf=>h f (by simp [hf])),step_restrict s U e (h e (by simp))]
    by_cases he : e.1∈U ∧ e.2∈U <;> simp [he]

/-- Sorted first-clock schedule: an edge with earlier time is in the prefix
before any edge with strictly later time. -/
theorem earlier_in_prefix {L A B : List (V×V)} {e f : V×V} (t : V×V→ℕ)
    (hL : L.Pairwise (fun u v=>t u<t v)) (h : L=A++f::B)
    (he : e∈L) (ht : t e<t f) : e∈A := by
  rw [h] at hL he
  rcases List.mem_append.mp he with ha|hb
  · exact ha
  · rcases List.mem_cons.mp hb with rfl|hb
    · exact (lt_irrefl _ ht).elim
    · have htail := List.pairwise_append.mp hL |>.2.1
      have hh := List.pairwise_cons.mp htail |>.1 e hb
      exact (lt_asymm ht hh).elim

/-- A target survives if every edge potentially deleting it has an earlier
meeting of that opponent with a vertex which is known to survive to the end. -/
theorem survives_protected {s : Finset V} {L : List (V×V)} {x : V}
    (hx : x∈s) (t : V×V→ℕ)
    (hL : L.Pairwise (fun u v=>t u<t v))
    (hprotect : ∀ e∈L, e.2=x → ∃ f∈L, f.2=e.1 ∧ f.1∈run s L ∧ t f<t e) :
    x∈run s L := by
  by_contra hd
  obtain ⟨A,B,e,hAB,hex,hewin⟩ := lost_cause hx hd
  have he : e∈L := by rw [hAB]; simp
  obtain ⟨f,hf,hfe,hfwin,hft⟩ := hprotect e he hex
  have hfA := earlier_in_prefix t hL hAB hf hft
  obtain ⟨C,D,hCD⟩ := List.append_of_mem hfA
  have hfull : L=C++f::(D++e::B) := by rw [hAB,hCD]; simp
  have hwinC : f.1∈run s C := final_in_prefix (hfull ▸ hfwin)
  have hlose : f.2∉step (run s C) f := winner_deletes hwinC
  have hsub : run s A ⊆ step (run s C) f := by
    rw [hCD,run_append,run_cons]
    exact run_subset _ _
  exact hlose (hfe ▸ hsub hewin)

end ALS
