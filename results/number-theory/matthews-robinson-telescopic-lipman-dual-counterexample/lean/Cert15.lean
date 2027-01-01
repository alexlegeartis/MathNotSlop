import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check15 : checkRow 15=true := by decide
theorem check16 : checkRow 16=true := by decide
end MR
