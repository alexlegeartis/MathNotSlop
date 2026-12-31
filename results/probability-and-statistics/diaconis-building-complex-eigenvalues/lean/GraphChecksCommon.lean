import FastTables

namespace DB
open Function
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def panelKeyOf (f:FlagMask) (k:Kind) : Nat :=
  if k.val=0 then f.p*65536+f.h
  else if k.val=1 then 4294967296+f.l*65536+f.h
  else 8589934592+f.l*65536+f.p

def panelOK (i:State) : Bool :=
  (List.finRange 3).all fun k=>decide
    (fpkey (fpid i k)=panelKeyOf (fflag i) k ∧ ∃ q:Fin 3, fpmem (fpid i k) q=i)

def localProjectionOK (i:State) : Bool :=
  (List.finRange 4).all fun c=>decide
    (fresidue c (fpr i c) ∧ (fdst i c=0 ↔ fresidue c i) ∧
      (fdst i c=0→fpr i c=i) ∧
      (0<fdst i c→FastAdj i (fnxt i c) ∧ fdst (fnxt i c) c+1=fdst i c))

/-- The panel key/cell certificate makes every true adjacent pair one
of these local tests. Same-chamber pairs do no harm. -/
def edgeOK (i:State) : Bool :=
  (List.finRange 3).all fun k=>
    (List.finRange 3).all fun j=>
      let l:=fpmem (fpid i k) j
      (List.finRange 4).all fun c=>decide
        (fdst i c≤fdst l c+1 ∧ (fdst i c=fdst l c+1→fpr i c=fpr l c))

def rowOK (i:State) : Bool := panelOK i && localProjectionOK i && edgeOK i

def chunkState (c:Fin 63) (k:Fin 5) : State :=
  ⟨5*c.val+k.val,by omega⟩

theorem chunkState_cover (i:State) : ∃ c:Fin 63, ∃k:Fin 5,chunkState c k=i := by
  refine ⟨⟨i.val/5,by omega⟩,⟨i.val%5,by omega⟩,?_⟩
  apply Fin.ext
  change 5*(i.val/5)+i.val%5=i.val
  omega

def chunkOK (c:Fin 63) : Bool := (List.finRange 5).all fun k=>rowOK (chunkState c k)

end DB
