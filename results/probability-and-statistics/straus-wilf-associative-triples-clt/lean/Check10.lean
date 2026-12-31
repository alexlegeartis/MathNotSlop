import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check100 : ∀ d e, Compatible (word 1 0 0 d e) → MotifBounds (word 1 0 0 d e) := by decide
theorem check101 : ∀ d e, Compatible (word 1 0 1 d e) → MotifBounds (word 1 0 1 d e) := by decide
theorem check102 : ∀ d e, Compatible (word 1 0 2 d e) → MotifBounds (word 1 0 2 d e) := by decide
theorem check103 : ∀ d e, Compatible (word 1 0 3 d e) → MotifBounds (word 1 0 3 d e) := by decide
end StrausWilf
