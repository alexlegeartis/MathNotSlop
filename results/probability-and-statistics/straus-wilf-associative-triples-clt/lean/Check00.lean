import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check000 : ∀ d e, Compatible (word 0 0 0 d e) → MotifBounds (word 0 0 0 d e) := by decide
theorem check001 : ∀ d e, Compatible (word 0 0 1 d e) → MotifBounds (word 0 0 1 d e) := by decide
theorem check002 : ∀ d e, Compatible (word 0 0 2 d e) → MotifBounds (word 0 0 2 d e) := by decide
theorem check003 : ∀ d e, Compatible (word 0 0 3 d e) → MotifBounds (word 0 0 3 d e) := by decide
end StrausWilf
