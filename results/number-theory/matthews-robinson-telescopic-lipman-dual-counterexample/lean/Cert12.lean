import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check12 : checkRow 12=true := by decide
theorem check13 : checkRow 13=true := by decide
theorem check14 : checkRow 14=true := by decide
end MR
