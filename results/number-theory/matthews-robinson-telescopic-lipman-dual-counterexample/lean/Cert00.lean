import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check00 : checkRow 0=true := by decide
theorem check01 : checkRow 1=true := by decide
theorem check02 : checkRow 2=true := by decide
end MR
