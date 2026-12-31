import History

namespace MS
open Set Filter
open scoped Topology
noncomputable section

def finitePolicy (P : Param) (s : Bool) (N : ℕ) : Policy :=
  fun h x =>
    let f := v P (N-h.length-1)
    if s then ⟨rowP (A f x) (B P f x) (F P f x),
      row_mem (B_le_A (v_profile P _).mono x) (F_le_A (v_profile P _).mono x)⟩
    else ⟨colP (A f x) (B P f x) (F P f x),
      col_mem (B_le_A (v_profile P _).mono x) (F_le_A (v_profile P _).mono x)⟩

theorem finite_row_at (P : Param) (N n : ℕ) (h : History) (x : ℝ)
    (hN : h.length+(n+1)=N) :
    (finitePolicy P true N h x).val = rowP (A (v P n) x) (B P (v P n) x) (F P (v P n) x) := by
  have hh : N-h.length-1=n := by omega
  simp [finitePolicy,hh]

theorem finite_col_at (P : Param) (N n : ℕ) (h : History) (x : ℝ)
    (hN : h.length+(n+1)=N) :
    (finitePolicy P false N h x).val = colP (A (v P n) x) (B P (v P n) x) (F P (v P n) x) := by
  have hh : N-h.length-1=n := by omega
  simp [finitePolicy,hh]

theorem profile_base_outside {P : Param} {f : ℝ→ℝ} (hf : Profile P f)
    {x : ℝ} (hx : ¬ Interior P x) : f x = base P x := by
  by_cases h0 : x≤0
  · rw [hf.low x h0,(base_profile P).low x h0]
  · have hR : P.R≤x := le_of_not_gt (fun h => hx ⟨lt_of_not_ge h0,h⟩)
    rw [hf.high x hR,(base_profile P).high x hR]

theorem finite_row_guarantee (P : Param) (N : ℕ) (q : Policy)
    (n : ℕ) (h : History) (x : ℝ) (hN : h.length+n=N) :
    v P n x≤expected P (finitePolicy P true N) q n h x (base P) := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : Interior P x
    · have h1 := ih ((true,true)::h) (x+1) (by simp; omega)
      have h2 := ih ((true,false)::h) (x-P.d) (by simp; omega)
      have h3 := ih ((false,true)::h) (x-P.a) (by simp; omega)
      have h4 := ih ((false,false)::h) (x+1) (by simp; omega)
      rw [expected,if_pos hx]
      have hmono := mix_mono (finitePolicy P true N h x).property.1
        (finitePolicy P true N h x).property.2 (q h x).property.1 (q h x).property.2 h1 h2 h3 h4
      rw [finite_row_at P N n h x hN] at hmono
      change mix (rowP (A (v P n) x) (B P (v P n) x) (F P (v P n) x)) (q h x).val
        (A (v P n) x) (B P (v P n) x) (F P (v P n) x) (A (v P n) x) ≤ _ at hmono
      rw [row_value (B_le_A (v_profile P n).mono x) (F_le_A (v_profile P n).mono x)] at hmono
      rw [finite_row_at P N n h x hN]
      change T P (v P n) x ≤ _
      rw [T_inside _ _ hx]
      exact hmono
    · rw [expected_outside _ _ _ _ _ _ hx,profile_base_outside (v_profile P _) hx]

theorem finite_col_guarantee (P : Param) (N : ℕ) (p : Policy)
    (n : ℕ) (h : History) (x : ℝ) (hN : h.length+n=N) :
    expected P p (finitePolicy P false N) n h x (base P)≤v P n x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : Interior P x
    · have h1 := ih ((true,true)::h) (x+1) (by simp; omega)
      have h2 := ih ((true,false)::h) (x-P.d) (by simp; omega)
      have h3 := ih ((false,true)::h) (x-P.a) (by simp; omega)
      have h4 := ih ((false,false)::h) (x+1) (by simp; omega)
      rw [expected,if_pos hx]
      have hmono := mix_mono (p h x).property.1 (p h x).property.2
        (finitePolicy P false N h x).property.1 (finitePolicy P false N h x).property.2 h1 h2 h3 h4
      rw [finite_col_at P N n h x hN] at hmono
      change _ ≤ mix (p h x).val (colP (A (v P n) x) (B P (v P n) x) (F P (v P n) x))
        (A (v P n) x) (B P (v P n) x) (F P (v P n) x) (A (v P n) x) at hmono
      rw [col_value (B_le_A (v_profile P n).mono x) (F_le_A (v_profile P n).mono x)] at hmono
      rw [finite_col_at P N n h x hN]
      change _ ≤ T P (v P n) x
      rw [T_inside _ _ hx]
      exact hmono
    · rw [expected_outside _ _ _ _ _ _ hx,profile_base_outside (v_profile P _) hx]

/-- A value is witnessed by an actual pair of saddle strategies. -/
def IsValue (pay : Policy → Policy → ℝ) (V : ℝ) : Prop :=
  ∃ p q, (∀ q', V≤pay p q') ∧ (∀ p', pay p' q≤V)

theorem finite_value (P : Param) (n : ℕ) (x : ℝ) :
    IsValue (fun p q => expected P p q n [] x (base P)) (v P n x) :=
  ⟨finitePolicy P true n,finitePolicy P false n,
    fun q => finite_row_guarantee P n q n [] x (by simp),
    fun p => finite_col_guarantee P n p n [] x (by simp)⟩

end
end MS
