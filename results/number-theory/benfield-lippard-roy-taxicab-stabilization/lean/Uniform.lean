import Bounds
namespace Taxicab
open Multiset

def special (k m : ℕ) (r : Fin (m+1)) : Multiset ℕ :=
  replicate r.val 4 + replicate ((m-r.val)*(2^k+1)) 2

def E0 (k m : ℕ) := m * weight k 4
def H (k m : ℕ) := m * (2^k+1)

theorem special_excess (k m : ℕ) (r : Fin (m+1)) :
    excess k (special k m r) = E0 k m := by
  have hr : r.val ≤ m := by have := r.isLt; omega
  unfold special E0
  rw [excess_add, excess_replicate, excess_replicate, mul_assoc (m-r.val),
    ← weight_four, ← add_mul, Nat.add_sub_of_le hr]

theorem special_card (k m : ℕ) (r : Fin (m+1)) :
    (special k m r).card ≤ H k m := by
  have hr : r.val ≤ m := by have := r.isLt; omega
  simp only [special, H, card_add, card_replicate]
  have h : r.val ≤ r.val * (2^k+1) := by
    have hh := Nat.mul_le_mul_left r.val (show 1 ≤ (2:ℕ)^k+1 from Nat.succ_pos _)
    simpa using hh
  calc
    r.val + (m-r.val)*(2^k+1) ≤ r.val*(2^k+1)+(m-r.val)*(2^k+1) := Nat.add_le_add_right h _
    _ = m*(2^k+1) := by rw [← add_mul, Nat.add_sub_of_le hr]

theorem special_allowed (k m : ℕ) (r : Fin (m+1)) : ∀ i ∈ special k m r, 2 ≤ i := by
  intro i hi
  rcases mem_add.mp hi with h | h <;> have := eq_of_mem_replicate h <;> omega

theorem special_inj (k m : ℕ) : Function.Injective (special k m) := by
  intro r s hs
  have h := congrArg (count 4) hs
  simpa [special, count_add, count_replicate, Fin.ext_iff] using h

-- Zenkin's established positive fixed-length Waring theorem, cited as
-- Benfield–Lippard (2025), arXiv:2404.08193v2, Theorem 1.1 p.2.
def PositiveWaring : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ j0 N : ℕ, 1 ≤ j0 ∧ 1 ≤ N ∧
    ∀ L : ℕ, N ≤ L → (reprs k j0 L).Nonempty

theorem waring_excess (waring : PositiveWaring) (k : ℕ) (hk : 2 ≤ k) :
    ∃ j0 B : ℕ, 1 ≤ j0 ∧ 1 ≤ B ∧ ∀ E, B ≤ E → (limited k j0 E).Nonempty := by
  obtain ⟨j0, N, hj, hN, hp⟩ := waring k hk
  refine ⟨j0, N, hj, hN, ?_⟩
  intro E hE
  obtain ⟨s, hs⟩ := hp (j0+E) (by omega)
  exact ⟨dropOnes s, drop_mem_limited k j0 E hs⟩

theorem many (k m j0 B : ℕ) (hk : 0 < k)
    (base : ∀ E, B ≤ E → (limited k j0 E).Nonempty)
    {j E : ℕ} (hj : H k m + j0 ≤ j) (hE : B + E0 k m ≤ E) :
    m+1 ≤ Pj k j E := by
  obtain ⟨s, hs⟩ := base (E-E0 k m) (by omega)
  have he : excess k s = E - E0 k m := hs.1.2
  let f : Fin (m+1) → Multiset ℕ := fun r => special k m r + s
  have hmap : ∀ r ∈ (Set.univ : Set (Fin (m+1))), f r ∈ limited k j E := by
    intro r _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rcases mem_add.mp hi with hi | hi
      · exact special_allowed k m r i hi
      · exact hs.1.1 i hi
    · change excess k (special k m r+s) = E
      rw [excess_add, special_excess, he]
      omega
    · change (special k m r+s).card ≤ j
      rw [card_add]
      have h := special_card k m r
      have hh := hs.2
      omega
  have hinj : Function.Injective f := by
    intro r q heq
    have hh := add_right_cancel heq
    exact special_inj k m hh
  have hc := Set.ncard_le_ncard_of_injOn f hmap hinj.injOn (finite_limited hk)
  simpa [Pj] using hc

theorem many_unlimited (k m j0 B : ℕ) (hk : 0 < k)
    (base : ∀ E, B ≤ E → (limited k j0 E).Nonempty)
    {E : ℕ} (hE : B + E0 k m ≤ E) : m+1 ≤ P k E := by
  have h := many k m j0 B hk base (j:=H k m+j0) le_rfl hE
  unfold Pj P at *
  exact h.trans (Set.ncard_le_ncard (fun _ hs => hs.1) (finite_parts hk))

end Taxicab
