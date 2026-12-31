import GraphChecksCommon

namespace DB
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunkOK56 : chunkOK (56:Fin 63)=true := by decide
theorem chunkOK57 : chunkOK (57:Fin 63)=true := by decide
theorem chunkOK58 : chunkOK (58:Fin 63)=true := by decide
theorem chunkOK59 : chunkOK (59:Fin 63)=true := by decide
theorem chunkOK60 : chunkOK (60:Fin 63)=true := by decide
theorem chunkOK61 : chunkOK (61:Fin 63)=true := by decide
theorem chunkOK62 : chunkOK (62:Fin 63)=true := by decide
end DB
