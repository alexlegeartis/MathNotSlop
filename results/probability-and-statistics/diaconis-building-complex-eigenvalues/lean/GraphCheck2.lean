import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK14 : chunkOK (14:Fin 63)=true := by decide
theorem chunkOK15 : chunkOK (15:Fin 63)=true := by decide
theorem chunkOK16 : chunkOK (16:Fin 63)=true := by decide
theorem chunkOK17 : chunkOK (17:Fin 63)=true := by decide
theorem chunkOK18 : chunkOK (18:Fin 63)=true := by decide
theorem chunkOK19 : chunkOK (19:Fin 63)=true := by decide
theorem chunkOK20 : chunkOK (20:Fin 63)=true := by decide
end DB
