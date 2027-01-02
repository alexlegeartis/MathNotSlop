import Move
import Mathlib.Algebra.Order.Floor.Semiring
namespace NearIso
open Set Filter Topology
noncomputable def k (n : ℕ) (s : I) : ℕ := max 1 ⌈s.val*((n:ℝ)+1)⌉₊
lemma k_pos n s : 0 < k n s := by unfold k; omega
lemma k_le n s : k n s ≤ n+1 := by
  unfold k
  apply max_le (by omega)
  apply (Nat.ceil_le.mpr ?_)
  push_cast
  have E := mul_le_mul_of_nonneg_right s.property.2 (by positivity : 0≤(n:ℝ)+1)
  simpa using E
noncomputable def grid (n : ℕ) (s : I) : X :=
  ⟨((k n s:ℝ)/((n:ℝ)+1), h n),Or.inr (mem_iUnion.mpr ⟨n,⟨⟨k n s,by have H:=k_le n s; omega⟩,rfl⟩⟩)⟩
lemma grid_pos n s : 0 < (grid n s).val.2 := h_pos n
lemma grid_xpos n s : 0 < (grid n s).val.1 := by
  change 0 < (k n s:ℝ)/((n:ℝ)+1)
  exact div_pos (by exact_mod_cast k_pos n s) (by positivity)
lemma grid_ne_z n s j : grid n s ≠ z j := by
  intro e
  have H := congrArg (fun x : X => x.val.1) e
  have H' := grid_xpos n s
  change (grid n s).val.1 = 0 at H
  linarith
lemma grid_ne_of_ne {n m : ℕ} (H : n ≠ m) (s t : I) : grid n s ≠ grid m t := by
  intro E
  exact H (h_anti.injective (congrArg (fun x : X=>x.val.2) E))
lemma grid_dist n s : dist (grid n s) (base s) ≤ h n := by
  change max (|(k n s:ℝ)/((n:ℝ)+1)-s.val|) (|h n-0|) ≤ h n
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have ht := Nat.le_ceil (s.val*((n:ℝ)+1))
  have e : ⌈s.val*((n:ℝ)+1)⌉₊ ≤ k n s := le_max_right _ _
  have a : s.val*((n:ℝ)+1) ≤ (k n s:ℝ) := ht.trans (by exact_mod_cast e)
  have b : (k n s:ℝ) ≤ s.val*((n:ℝ)+1)+1 := by
    simp only [k,Nat.cast_max]
    apply max_le
    · have E := mul_nonneg s.property.1 hn.le
      norm_num only [Nat.cast_one]
      linarith only [E]
    · exact (Nat.ceil_lt_add_one (mul_nonneg s.property.1 hn.le)).le
  have c := (le_div_iff₀ hn).mpr a
  have d : (k n s:ℝ)/((n:ℝ)+1) ≤ s.val + h n := by
    rw [div_le_iff₀ hn]
    unfold h
    rw [add_mul,div_mul_cancel₀ _ hn.ne']
    exact b
  rw [abs_of_nonneg (sub_nonneg.mpr c),sub_zero,abs_of_nonneg (h_pos n).le]
  exact max_le (by linarith) le_rfl
lemma grid_limit (s : I) : Tendsto (fun n => grid n s) atTop (𝓝 (base s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _=>dist_nonneg) (fun n=>grid_dist n s) h_lim
lemma not_iso_base (s : I) : ¬ IsOpen ({base s} : Set X) := by
  intro ho
  have E := (grid_limit s).eventually (ho.mem_nhds (mem_singleton (base s)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp E
  have H := congrArg (fun x : X=>x.val.2) (mem_singleton_iff.mp (hn n le_rfl))
  change h n=0 at H
  exact (h_pos n).ne' H
lemma iso_iff (x : X) : IsOpen ({x} : Set X) ↔ 0 < x.val.2 := by
  constructor
  · intro H
    by_contra hp
    have hz : x.val.2=0 := le_antisymm (not_lt.mp hp) (bounds x.property).2.1
    let s : I := ⟨x.val.1,(bounds x.property).1⟩
    have E : x = base s := Subtype.ext (Prod.ext rfl hz)
    exact not_iso_base s (E ▸ H)
  · exact isolated_of_pos x
end NearIso
