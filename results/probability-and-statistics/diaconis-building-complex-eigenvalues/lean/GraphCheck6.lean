import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK42 : chunkOK (42:Fin 63)=true := by decide
theorem chunkOK43 : chunkOK (43:Fin 63)=true := by decide
theorem chunkOK44 : chunkOK (44:Fin 63)=true := by decide
theorem chunkOK45 : chunkOK (45:Fin 63)=true := by decide
theorem chunkOK46 : chunkOK (46:Fin 63)=true := by decide
theorem chunkOK47 : chunkOK (47:Fin 63)=true := by decide
theorem chunkOK48 : chunkOK (48:Fin 63)=true := by decide
end DB
