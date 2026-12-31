import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK7 : chunkOK (7:Fin 63)=true := by decide
theorem chunkOK8 : chunkOK (8:Fin 63)=true := by decide
theorem chunkOK9 : chunkOK (9:Fin 63)=true := by decide
theorem chunkOK10 : chunkOK (10:Fin 63)=true := by decide
theorem chunkOK11 : chunkOK (11:Fin 63)=true := by decide
theorem chunkOK12 : chunkOK (12:Fin 63)=true := by decide
theorem chunkOK13 : chunkOK (13:Fin 63)=true := by decide
end DB
