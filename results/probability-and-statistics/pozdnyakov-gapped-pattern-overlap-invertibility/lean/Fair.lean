import Base
open scoped BigOperators
namespace Poz
noncomputable section
variable {A : Type*} [DecidableEq A] [Fintype A]

lemma fair_delta {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) (v:Option A) :
    ∑ a, π a*delta π (some a) v=1 := by
  cases v with
  | none => simpa [delta] using hone
  | some b =>
    simp only [delta,Option.some.injEq,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq']
    simp [ne_of_gt (hp b)]

lemma pay_append_average {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1)
    (w T:List (Option A)) :
    ∑ a,π a*pay π (w++[some a]) T= if w.length<T.length then pay π w T else 0 := by
  induction w generalizing T with
  | nil => cases T with
    | nil => simp [pay]
    | cons v T => simpa [pay] using fair_delta hp hone v
  | cons u w ih => cases T with
    | nil => simp [pay]
    | cons v T =>
      simp only [List.cons_append,pay,List.length_cons,Nat.add_lt_add_iff_right]
      calc
        _ = delta π u v * (∑ a,π a*pay π (w++[some a]) T) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha; ring
        _ = _ := by rw [ih]; split <;> simp

def NoComplete (π:A→ℝ) (w T:List (Option A)) : Prop :=
  ∀ u:List (Option A),u <:+ w → u.length=T.length → pay π u T=0

lemma noComplete_tail {π:A→ℝ} {w T:List (Option A)} {u:Option A}
    (h:NoComplete π (u::w) T) : NoComplete π w T := by
  intro v hv hlen
  obtain ⟨q,hq⟩:=hv
  exact h v ⟨u::q,by simpa using congrArg (List.cons u) hq⟩ hlen

/-- Fair one-step recursion for capital normalized by the elapsed time's
entry discount. There is one fresh entrant from this team. -/
theorem overlap_average {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1)
    (α:ℝ) (T:List (Option A)) (hT:T≠[]) (w:List (Option A))
    (h:NoComplete π w T) :
    ∑ a,π a*overlap π α T (w++[some a]) = α⁻¹*overlap π α T w+1 := by
  induction w with
  | nil =>
    have hp1:=pay_append_average hp hone ([]:List (Option A)) T
    have hl:0<T.length := List.length_pos_iff.mpr hT
    simpa [pay,overlap,hl] using hp1
  | cons u w ih =>
    have hh := ih (noComplete_tail h)
    simp only [List.cons_append,overlap_cons,List.length_append,List.length_singleton,pow_succ]
    calc
      _ = (α⁻¹)^(w.length+1) * (∑ a,π a*pay π ((u::w)++[some a]) T) +
          ∑ a,π a*overlap π α T (w++[some a]) := by
        rw [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [List.cons_append,pow_succ]; ring
      _ = _ := by
        rw [pay_append_average hp hone,hh]
        by_cases H:(u::w).length<T.length
        · rw [if_pos H]; simp only [List.length_cons,pow_succ,overlap_cons]; ring
        · rw [if_neg H]
          have hz : pay π (u::w) T=0 := by
            rcases (le_of_not_gt H).lt_or_eq with hl|he
            · exact pay_zero_of_length π hl
            · exact h _ ⟨[],rfl⟩ he.symm
          rw [hz]; ring

lemma overlap_suffix_if_length {π:A→ℝ} {α:ℝ} {T:List (Option A)}
    (w:List (Option A)) (L:ℕ) (hL:T.length≤L) :
    overlap π α T w=overlap π α T (w.drop (w.length-L)) := by
  induction w with
  | nil => simp
  | cons u w ih =>
    by_cases H:w.length+1≤L
    · have hzero:(u::w).length-L=0 := Nat.sub_eq_zero_of_le H
      rw [hzero,List.drop_zero]
    · have hl:T.length<(u::w).length := by simp only [List.length_cons]; omega
      have hd:(u::w).length-L=(w.length-L)+1 := by simp only [List.length_cons]; omega
      rw [overlap_cons,pay_zero_of_length π hl,mul_zero,zero_add,ih,hd,List.drop_succ_cons]

end
end Poz
