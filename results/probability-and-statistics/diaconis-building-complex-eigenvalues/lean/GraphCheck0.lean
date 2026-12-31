import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK0 : chunkOK (0:Fin 63)=true := by decide
theorem chunkOK1 : chunkOK (1:Fin 63)=true := by decide
theorem chunkOK2 : chunkOK (2:Fin 63)=true := by decide
theorem chunkOK3 : chunkOK (3:Fin 63)=true := by decide
theorem chunkOK4 : chunkOK (4:Fin 63)=true := by decide
theorem chunkOK5 : chunkOK (5:Fin 63)=true := by decide
theorem chunkOK6 : chunkOK (6:Fin 63)=true := by decide
end DB
