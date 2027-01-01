import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check06 : checkRow 6=true := by decide
theorem check07 : checkRow 7=true := by decide
theorem check08 : checkRow 8=true := by decide
end MR
