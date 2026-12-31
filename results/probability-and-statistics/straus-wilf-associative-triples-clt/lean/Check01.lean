import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check010 : ∀ d e, Compatible (word 0 1 0 d e) → MotifBounds (word 0 1 0 d e) := by decide
theorem check011 : ∀ d e, Compatible (word 0 1 1 d e) → MotifBounds (word 0 1 1 d e) := by decide
theorem check012 : ∀ d e, Compatible (word 0 1 2 d e) → MotifBounds (word 0 1 2 d e) := by decide
theorem check013 : ∀ d e, Compatible (word 0 1 3 d e) → MotifBounds (word 0 1 3 d e) := by decide
end StrausWilf
