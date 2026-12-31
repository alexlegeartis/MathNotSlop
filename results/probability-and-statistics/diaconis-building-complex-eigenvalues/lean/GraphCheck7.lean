import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK49 : chunkOK (49:Fin 63)=true := by decide
theorem chunkOK50 : chunkOK (50:Fin 63)=true := by decide
theorem chunkOK51 : chunkOK (51:Fin 63)=true := by decide
theorem chunkOK52 : chunkOK (52:Fin 63)=true := by decide
theorem chunkOK53 : chunkOK (53:Fin 63)=true := by decide
theorem chunkOK54 : chunkOK (54:Fin 63)=true := by decide
theorem chunkOK55 : chunkOK (55:Fin 63)=true := by decide
end DB
