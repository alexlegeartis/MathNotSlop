import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK21 : chunkOK (21:Fin 63)=true := by decide
theorem chunkOK22 : chunkOK (22:Fin 63)=true := by decide
theorem chunkOK23 : chunkOK (23:Fin 63)=true := by decide
theorem chunkOK24 : chunkOK (24:Fin 63)=true := by decide
theorem chunkOK25 : chunkOK (25:Fin 63)=true := by decide
theorem chunkOK26 : chunkOK (26:Fin 63)=true := by decide
theorem chunkOK27 : chunkOK (27:Fin 63)=true := by decide
end DB
