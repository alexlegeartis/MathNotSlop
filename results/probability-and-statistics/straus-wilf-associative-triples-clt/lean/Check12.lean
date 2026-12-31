import Word
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check120 : ∀ d e, Compatible (word 1 2 0 d e) → MotifBounds (word 1 2 0 d e) := by decide
theorem check121 : ∀ d e, Compatible (word 1 2 1 d e) → MotifBounds (word 1 2 1 d e) := by decide
theorem check122 : ∀ d e, Compatible (word 1 2 2 d e) → MotifBounds (word 1 2 2 d e) := by decide
theorem check123 : ∀ d e, Compatible (word 1 2 3 d e) → MotifBounds (word 1 2 3 d e) := by decide
end StrausWilf
