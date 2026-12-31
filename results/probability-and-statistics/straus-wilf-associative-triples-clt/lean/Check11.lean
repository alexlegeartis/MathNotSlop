import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check110 : ∀ d e, Compatible (word 1 1 0 d e) → MotifBounds (word 1 1 0 d e) := by decide
theorem check111 : ∀ d e, Compatible (word 1 1 1 d e) → MotifBounds (word 1 1 1 d e) := by decide
theorem check112 : ∀ d e, Compatible (word 1 1 2 d e) → MotifBounds (word 1 1 2 d e) := by decide
theorem check113 : ∀ d e, Compatible (word 1 1 3 d e) → MotifBounds (word 1 1 3 d e) := by decide
end StrausWilf
