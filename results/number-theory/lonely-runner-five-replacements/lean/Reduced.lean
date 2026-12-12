import Concrete
import PackedLeaf

namespace OSP.LonelyRunner

def prefixTimes (rm : List Nat) : List (Nat × Nat) :=
  (((survivors (kept rm) witnessTimes).reverse).take 63).reverse

theorem prefixTimes_subset (rm : List Nat) :
    ∀ t ∈ prefixTimes rm, t ∈ survivors (kept rm) witnessTimes := by
  intro t h
  simp only [prefixTimes,List.mem_reverse] at h
  exact List.mem_reverse.mp ((List.take_sublist _ _).subset h)

def runPacked (ts : List (Nat × Nat)) (b : List Nat) (k : Nat) : Bool :=
  let avail := allowedCode ts
  let rows := memoRows avail ts.length
  let lookup := fun i => if h : i < rows.size then rows[i] else rowFor avail i
  searchFast lookup k (inputCode b ts)

theorem runPacked_no_cover (ts : List (Nat × Nat)) (b : List Nat) (k : Nat)
    (h : runPacked ts b k = false) :
    ¬ covers badTime externalSpeeds k (survivors b ts) := by
  apply packed_input_sufficient b ts k
  change searchFast (lookupRow (allowedCode ts) ts.length) k (inputCode b ts) = false at h
  rwa [lookupRow_eq, searchFast_eq] at h

def checkReduced (rm : List Nat) : Bool :=
  if runPacked (prefixTimes rm) [] rm.length then
    !(runPacked witnessTimes (kept rm) rm.length)
  else true

theorem checkReduced_no_cover (rm : List Nat) (h : checkReduced rm = true) :
    ¬ covers badTime externalSpeeds rm.length (survivors (kept rm) witnessTimes) := by
  cases hpre : runPacked (prefixTimes rm) [] rm.length with
  | false =>
    have hn := runPacked_no_cover (prefixTimes rm) [] rm.length hpre
    simp [survivors] at hn
    rintro ⟨use,hlen,hav,hcov⟩
    exact hn ⟨use,hlen,hav,fun t ht => hcov t (prefixTimes_subset rm _ ht)⟩
  | true =>
    have hfull : runPacked witnessTimes (kept rm) rm.length = false := by
      simpa [checkReduced,hpre] using h
    exact runPacked_no_cover _ _ _ hfull

def verifyReduced : Bool := (sublistsThrough original 5).all checkReduced

theorem exact_result_of_reduced_replay (h : verifyReduced = true) (V : Finset Nat) (hV : V.card = 15)
    (hrange : ∀ v ∈ V, 1 ≤ v ∧ v ≤ 256)
    (hbase : 10 ≤ (V ∩ original.toFinset).card) :
    ∃ t : ℝ, ∀ v ∈ V, separated ((v : ℝ)*t) := by
  apply five_replacement_family_of_checked_certificate witnessTimes witnessTimes_pos ?_ V hV hrange hbase
  intro rm hr h5
  have hn := checkReduced_no_cover rm
    (List.all_eq_true.mp h rm (sublistsThrough_complete hr 5 h5))
  cases he : search badTime externalSpeeds rm.length (survivors (kept rm) witnessTimes)
  · rfl
  · exact False.elim (hn ((search_correct _ _ _ _).mp he))

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.exact_result_of_reduced_replay
