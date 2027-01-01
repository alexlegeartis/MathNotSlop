import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check09 : checkRow 9=true := by decide
theorem check10 : checkRow 10=true := by decide
theorem check11 : checkRow 11=true := by decide
end MR
