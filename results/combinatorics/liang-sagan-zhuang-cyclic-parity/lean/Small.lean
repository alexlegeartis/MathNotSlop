import Rank
import Mathlib.Data.List.Permutation

namespace CyclicParity

/-- Representatives beginning at the least letter, after standardization. -/
def smallReps : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | 2 => [[1,2]]
  | 3 => [[1,2,3],[1,3,2]]
  | 4 => [[1,2,3,4],[1,2,4,3],[1,3,2,4],[1,3,4,2],[1,4,2,3],[1,4,3,2]]
  | _ => []

/-- Exact bounded check, by kernel reduction (not native_decide). -/
theorem small_reps_complete (n : ℕ) (hn : n≤4) :
    ∀ w∈(List.range' 1 n).permutations', ∃ r∈smallReps n, w.IsRotated r := by
  have H : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl <;> decide

def ExceptionalPair (u v : List ℕ) : Prop :=
  (u=[1,2,4,3] ∧ v=[1,3,4,2]) ∨ (u=[1,3,4,2] ∧ v=[1,2,4,3]) ∨
  (u=[1,3,2,4] ∧ v=[1,4,2,3]) ∨ (u=[1,4,2,3] ∧ v=[1,3,2,4])

/-- Exact bounded check of all descent profiles of normalized representatives. -/
theorem small_desc_classes (n : ℕ) (hn : n≤4) :
    ∀ u∈smallReps n,∀ v∈smallReps n,
      (descWord u).IsRotated (descWord v) → u=v ∨ ExceptionalPair u v := by
  have H : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  unfold ExceptionalPair
  rcases H with rfl | rfl | rfl | rfl | rfl <;> decide

theorem output_row1 :
    outputs [1] [2,3,4] = [[1,2,3,4],[1,3,4,2],[1,4,2,3]] := by
  simp [outputs,anchor,shuffles,List.cyclicPermutations] <;> decide

theorem output_row2 :
    outputs [2] [1,3,4] = [[2,1,3,4],[2,3,4,1],[2,4,1,3]] := by
  simp [outputs,anchor,shuffles,List.cyclicPermutations] <;> decide

theorem output_row3 :
    outputs [3] [1,2,4] = [[3,1,2,4],[3,2,4,1],[3,4,1,2]] := by
  simp [outputs,anchor,shuffles,List.cyclicPermutations] <;> decide

theorem compatible_length4_pairs {α : Type*} (s : List ℕ→α)
    (hs : CyclicStatistic s) (hc : Compatible s) :
    s [1,2,4,3]=s [1,3,4,2] ∧ s [1,3,2,4]=s [1,4,2,3] := by
  have S2 : s [2]=s [1] := by
    exact hs.2 [1] (by decide) (fun x => x+1) (by decide)
  have S3 : s [3]=s [1] := by
    exact hs.2 [1] (by decide) (fun x => x+2) (by decide)
  have T1 : s [2,3,4]=s [1,2,3] := by
    exact hs.2 [1,2,3] (by decide) (fun x => x+1) (by decide)
  have T2 : s [1,3,4]=s [1,2,3] := by
    exact hs.2 [1,2,3] (by decide) (fun x => if x=1 then 1 else x+1) (by decide)
  have T3 : s [1,2,4]=s [1,2,3] := by
    exact hs.2 [1,2,3] (by decide) (fun x => if x≤2 then x else x+1) (by decide)
  have H12 := hc [1] [2,3,4] [2] [1,3,4] (by decide) (by decide)
    (by decide) (by decide) S2.symm (T1.trans T2.symm)
  have H23 := hc [2] [1,3,4] [3] [1,2,4] (by decide) (by decide)
    (by decide) (by decide) (S2.trans S3.symm) (T2.trans T3.symm)
  have E21 : s [2,1,3,4] = s [1,3,4,2] := hs.1 _ _ (by decide) (by decide)
  have E22 : s [2,3,4,1] = s [1,2,3,4] := hs.1 _ _ (by decide) (by decide)
  have E23 : s [2,4,1,3] = s [1,3,2,4] := hs.1 _ _ (by decide) (by decide)
  have E31 : s [3,1,2,4] = s [1,2,4,3] := hs.1 _ _ (by decide) (by decide)
  have E32 : s [3,2,4,1] = s [1,3,2,4] := hs.1 _ _ (by decide) (by decide)
  have E33 : s [3,4,1,2] = s [1,2,3,4] := hs.1 _ _ (by decide) (by decide)
  simp only [output_row1,output_row2,List.map_cons,List.map_nil,E21,E22,E23] at H12
  simp only [output_row2,output_row3,List.map_cons,List.map_nil,E21,E22,E23,E31,E32,E33] at H23
  have P12 : ([s [1,2,3,4],s [1,3,4,2],s [1,4,2,3]]).Perm
      [s [1,2,3,4],s [1,3,4,2],s [1,3,2,4]] :=
    H12.trans (List.Perm.swap _ _ _)
  have Q12 := P12.cons_inv.cons_inv
  have E12 : s [1,4,2,3]=s [1,3,2,4] := List.cons.inj (List.perm_singleton.mp Q12) |>.1
  have P23 : ([s [1,2,3,4],s [1,3,2,4],s [1,3,4,2]]).Perm
      [s [1,2,3,4],s [1,3,2,4],s [1,2,4,3]] := by
    have p : ([s [1,2,3,4],s [1,3,2,4]] ++ [s [1,3,4,2]]).Perm
        ([s [1,3,4,2]] ++ [s [1,2,3,4],s [1,3,2,4]]) := List.perm_append_comm
    have q : ([s [1,2,4,3],s [1,3,2,4]] ++ [s [1,2,3,4]]).Perm
        ([s [1,2,3,4]] ++ [s [1,2,4,3],s [1,3,2,4]]) := List.perm_append_comm
    exact p.trans (H23.trans (q.trans (List.Perm.cons _ (List.Perm.swap _ _ _))))
  have Q23 := P23.cons_inv.cons_inv
  have E23' : s [1,3,4,2]=s [1,2,4,3] := List.cons.inj (List.perm_singleton.mp Q23) |>.1
  exact ⟨E23'.symm,E12.symm⟩

theorem exception_values_equal {α : Type*} (s : List ℕ→α)
    (hs : CyclicStatistic s) (hc : Compatible s) {u v : List ℕ} (h : ExceptionalPair u v) :
    s u=s v := by
  have H := compatible_length4_pairs s hs hc
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact H.1
  · exact H.1.symm
  · exact H.2
  · exact H.2.symm

/-- Every cyclic shuffle-compatible statistic is a descent statistic on every
    pair of words of equal length at most four, on arbitrary distinct labels. -/
theorem minimal_length_five {α : Type*} (s : List ℕ→α)
    (hs : CyclicStatistic s) (hc : Compatible s) {u v : List ℕ}
    (hu : u.Nodup) (hv : v.Nodup) (he : u.length=v.length) (hn : u.length≤4)
    (hd : (descWord u).IsRotated (descWord v)) : s u=s v := by
  have P := List.mem_permutations'.mpr (ranked_perm u hu)
  have Q := List.mem_permutations'.mpr (ranked_perm v hv)
  rw [←he] at Q
  obtain ⟨r,hr,hur⟩ := small_reps_complete u.length hn (ranked u) P
  obtain ⟨t,ht,hvt⟩ := small_reps_complete u.length hn (ranked v) Q
  have H1 := descWord_rotation hur
  have H2 := descWord_rotation hvt
  rw [ranked_descWord] at H1 H2
  have H := H1.symm.trans (hd.trans H2)
  have E := small_desc_classes u.length hn r hr t ht H
  have E' : s r=s t := E.elim (congrArg s) (exception_values_equal s hs hc)
  calc
    s u = s (ranked u) := (ranked_stat hs u hu).symm
    _ = s r := hs.1 _ _ (ranked_nodup u hu) hur
    _ = s t := E'
    _ = s (ranked v) := (hs.1 _ _ (ranked_nodup v hv) hvt).symm
    _ = s v := ranked_stat hs v hv

end CyclicParity
