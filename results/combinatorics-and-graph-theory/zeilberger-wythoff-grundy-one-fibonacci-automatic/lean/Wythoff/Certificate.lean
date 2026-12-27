import Wythoff.Tests

namespace Wythoff

-- Separate kernel reductions bound peak memory.
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem batch0 : batch 0 = true := by decide +kernel
theorem batch1 : batch 1 = true := by decide +kernel
theorem batch2 : batch 2 = true := by decide +kernel
theorem batch3 : batch 3 = true := by decide +kernel
theorem batch4 : batch 4 = true := by decide +kernel
theorem batch5 : batch 5 = true := by decide +kernel
theorem batch6 : batch 6 = true := by decide +kernel
theorem batch7 : batch 7 = true := by decide +kernel
theorem batch8 : batch 8 = true := by decide +kernel
theorem batch9 : batch 9 = true := by decide +kernel
theorem batch10 : batch 10 = true := by decide +kernel
theorem batch11 : batch 11 = true := by decide +kernel
theorem batch12 : batch 12 = true := by decide +kernel
theorem batch13 : batch 13 = true := by decide +kernel
theorem batch14 : batch 14 = true := by decide +kernel
theorem batch15 : finalBatch = true := by decide +kernel

theorem verified {i : Nat} (hi : i < totalBlocks) : verify i = true := by
  unfold totalBlocks at hi
  by_cases h : i < 960
  · have hb : ∀ k, k < 15 → batch k = true := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch0
      · exact batch1
      · exact batch2
      · exact batch3
      · exact batch4
      · exact batch5
      · exact batch6
      · exact batch7
      · exact batch8
      · exact batch9
      · exact batch10
      · exact batch11
      · exact batch12
      · exact batch13
      · exact batch14
    have t := checked (hb (i/64) (by omega)) (i := i%64) (by omega)
    change verify (i / 64 * 64 + i%64) = true at t
    rwa [show i / 64 * 64 + i%64 = i by omega] at t
  · have t := checked batch15 (i := i - 960) (by unfold totalBlocks; omega)
    change verify (15*64+(i-960)) = true at t
    rwa [show 15*64+(i-960) = i by omega] at t

theorem local_ok {i : Nat} (hi : i < totalBlocks) : checkLocal (block i) = true := by
  have t := verified hi
  simp only [verify, Bool.and_eq_true] at t
  exact t.1.1

theorem rows_pass (g : Bool) {i : Nat} (hi : i < totalBlocks) : checkRows g (block i) = true := by
  have t := verified hi
  simp only [verify, Bool.and_eq_true] at t
  cases g
  · exact t.2
  · exact t.1.2

end Wythoff
