import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check020 : ∀ d e, Compatible (word 0 2 0 d e) → MotifBounds (word 0 2 0 d e) := by decide
theorem check021 : ∀ d e, Compatible (word 0 2 1 d e) → MotifBounds (word 0 2 1 d e) := by decide
theorem check022 : ∀ d e, Compatible (word 0 2 2 d e) → MotifBounds (word 0 2 2 d e) := by decide
theorem check023 : ∀ d e, Compatible (word 0 2 3 d e) → MotifBounds (word 0 2 3 d e) := by decide
end StrausWilf
