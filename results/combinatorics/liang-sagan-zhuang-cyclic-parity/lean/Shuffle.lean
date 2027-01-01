import Parity
import Mathlib.Data.List.Nodup

namespace CyclicParity

/-- Enumerate all interleavings, counting choices of positions. -/
def shuffles : List ℕ → List ℕ → List (List ℕ)
  | [], ys => [ys]
  | x::xs, [] => [x::xs]
  | x::xs, y::ys =>
    (shuffles xs (y::ys)).map (List.cons x) ++
    (shuffles (x::xs) ys).map (List.cons y)
termination_by xs ys => xs.length + ys.length

/-- Inductive order-preserving interleaving relation. -/
inductive Interleaving : List ℕ → List ℕ → List ℕ → Prop
  | nil : Interleaving [] [] []
  | left {xs ys w} (x : ℕ) : Interleaving xs ys w → Interleaving (x::xs) ys (x::w)
  | right {xs ys w} (y : ℕ) : Interleaving xs ys w → Interleaving xs (y::ys) (y::w)

theorem shuffles_nil_right (xs : List ℕ) : shuffles xs [] = [xs] := by cases xs <;> simp [shuffles]

theorem shuffles_length (xs ys : List ℕ) :
    (shuffles xs ys).length = (xs.length + ys.length).choose xs.length := by
  induction xs generalizing ys with
  | nil => simp [shuffles]
  | cons x xs ih =>
    induction ys with
    | nil => simp [shuffles]
    | cons y ys ihy =>
      simp only [shuffles, List.length_append, List.length_map]
      rw [ih, ihy]
      simp only [List.length_cons]
      rw [show xs.length+1+(ys.length+1) = (xs.length+(ys.length+1))+1 by omega,
        Nat.choose_succ_succ']
      rw [show xs.length + 1 + ys.length = xs.length + (ys.length+1) by omega]

theorem interleave_nil_left (ys : List ℕ) : Interleaving [] ys ys := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih => exact .right y ih

theorem interleave_nil_right (xs : List ℕ) : Interleaving xs [] xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .left x ih

theorem interleave_mem {xs ys w : List ℕ} (h : Interleaving xs ys w) :
    w ∈ shuffles xs ys := by
  induction h with
  | nil => simp [shuffles]
  | @left xs ys w x h ih =>
    cases ys with
    | nil => simpa [shuffles, shuffles_nil_right] using ih
    | cons y ys =>
      simp only [shuffles, List.mem_append, List.mem_map]
      exact Or.inl ⟨w,ih,rfl⟩
  | @right xs ys w y h ih =>
    cases xs with
    | nil => simpa [shuffles] using ih
    | cons x xs =>
      simp only [shuffles, List.mem_append, List.mem_map]
      exact Or.inr ⟨w,ih,rfl⟩

theorem mem_interleave {xs ys w : List ℕ} (h : w ∈ shuffles xs ys) :
    Interleaving xs ys w := by
  induction xs generalizing ys w with
  | nil =>
    simp [shuffles] at h
    subst w
    exact interleave_nil_left ys
  | cons x xs ih =>
    induction ys generalizing w with
    | nil =>
      simp [shuffles] at h
      subst w
      exact interleave_nil_right _
    | cons y ys ihy =>
      simp only [shuffles, List.mem_append, List.mem_map] at h
      rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · exact .left x (ih hv)
      · exact .right y (ihy hv)

theorem mem_shuffles_iff {xs ys w : List ℕ} :
    w ∈ shuffles xs ys ↔ Interleaving xs ys w :=
  ⟨mem_interleave, interleave_mem⟩

theorem interleave_perm {xs ys w : List ℕ} (h : Interleaving xs ys w) :
    w.Perm (xs++ys) := by
  induction h with
  | nil => simp
  | left x h ih => exact List.Perm.cons x ih
  | @right xs ys w y h ih =>
    exact (List.Perm.cons y ih).trans (by
      simpa [List.append_assoc] using
        List.Perm.append_right ys (List.perm_append_comm : ([y]++xs).Perm (xs++[y])))

theorem shuffles_word_length {xs ys w : List ℕ} (h : w ∈ shuffles xs ys) :
    w.length = xs.length+ys.length := by
  simpa using (interleave_perm (mem_interleave h)).length_eq

/-- Signed sum of the shuffles with a fixed prefix. -/
def linSign (w : List ℕ) : ℤ := if inv w % 2 = 0 then 1 else -1

def signSum (pre xs ys : List ℕ) : ℤ :=
  ((shuffles xs ys).map (fun w => linSign (pre++w))).sum

theorem linSign_swap (pre w : List ℕ) {x y : ℕ} (hne : x ≠ y) :
    linSign ((pre++[x,y])++w) = -linSign ((pre++[y,x])++w) := by
  have H := inv_swap_adjacent pre w hne
  simp only [List.append_assoc, List.cons_append, List.nil_append] at H ⊢
  unfold linSign
  split <;> split <;> omega

theorem sum_swap_map (l : List (List ℕ)) (pre : List ℕ) {x y : ℕ} (h : x ≠ y) :
    (l.map (fun w => linSign ((pre++[x,y])++w))).sum +
      (l.map (fun w => linSign ((pre++[y,x])++w))).sum = 0 := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [linSign_swap pre w h]
    omega

theorem sum_mixed (pre xs ys : List ℕ) {x y : ℕ} (h : x ≠ y) :
    signSum (pre++[x,y]) xs ys + signSum (pre++[y,x]) xs ys = 0 :=
  sum_swap_map _ _ h

theorem signSum_cons_cons (pre xs ys : List ℕ) (x y : ℕ) :
    signSum pre (x::xs) (y::ys) =
      signSum (pre++[x]) xs (y::ys) + signSum (pre++[y]) (x::xs) ys := by
  simp [signSum, shuffles, List.map_map, Function.comp_def, List.append_assoc]

theorem signSum_left_second (pre xs ys : List ℕ) (x y : ℕ) :
    signSum (pre++[x]) xs (y::ys) =
      signSum (pre++[x,y]) xs ys +
      (match xs with | [] => 0 | a::as => signSum (pre++[x,a]) as (y::ys)) := by
  cases xs with
  | nil => simp [signSum, shuffles, List.append_assoc]
  | cons a as =>
    rw [signSum_cons_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    omega

theorem signSum_right_second (pre xs ys : List ℕ) (x y : ℕ) :
    signSum (pre++[y]) (x::xs) ys =
      signSum (pre++[y,x]) xs ys +
      (match ys with | [] => 0 | a::as => signSum (pre++[y,a]) (x::xs) as) := by
  cases ys with
  | nil => simp [signSum, shuffles_nil_right, List.append_assoc]
  | cons a as =>
    rw [signSum_cons_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

def CrossDistinct (xs ys : List ℕ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y

theorem signSum_odd_odd (pre xs ys : List ℕ)
    (hx : xs.length % 2 = 1) (hy : ys.length % 2 = 1)
    (h : CrossDistinct xs ys) : signSum pre xs ys = 0 := by
  let n := xs.length + ys.length
  have hn : xs.length + ys.length = n := rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing pre xs ys with
  | h n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have hxy : x ≠ y := h x (by simp) y (by simp)
        have hL : (match xs with | [] => 0 | a::as => signSum (pre++[x,a]) as (y::ys)) = 0 := by
          cases xs with
          | nil => rfl
          | cons a as =>
            have ht : as.length % 2 = 1 := by simp only [List.length_cons] at hx; omega
            exact ih (as.length+(y::ys).length) (by simp only [List.length_cons] at hn ⊢; omega)
              _ _ _ ht hy (fun b hb c hc => h b (by simp [hb]) c hc) rfl
        have hR : (match ys with | [] => 0 | a::as => signSum (pre++[y,a]) (x::xs) as) = 0 := by
          cases ys with
          | nil => rfl
          | cons a as =>
            have ht : as.length % 2 = 1 := by simp only [List.length_cons] at hy; omega
            exact ih ((x::xs).length+as.length) (by simp only [List.length_cons] at hn ⊢; omega)
              _ _ _ hx ht (fun b hb c hc => h b hb c (by simp [hc])) rfl
        rw [signSum_cons_cons, signSum_left_second, signSum_right_second, hL,hR]
        simpa using sum_mixed pre xs ys hxy

end CyclicParity
