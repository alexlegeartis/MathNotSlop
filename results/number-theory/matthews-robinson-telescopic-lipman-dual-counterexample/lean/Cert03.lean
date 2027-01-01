import Raw
namespace MR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check03 : checkRow 3=true := by decide
theorem check04 : checkRow 4=true := by decide
theorem check05 : checkRow 5=true := by decide
end MR
