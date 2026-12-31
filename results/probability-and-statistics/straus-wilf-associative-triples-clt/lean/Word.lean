import Motif
namespace StrausWilf
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mk6 {A:Type*}(a b c d e f:A) (i:Fin 6) : A := if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else if i=4 then e else f

def word (a:Fin 2)(b:Fin 3)(c:Fin 4)(d:Fin 5)(e:Fin 6):Fin 6→Fin 6 :=
  mk6 0 (Fin.castLE (by decide:2≤6) a) (Fin.castLE (by decide:3≤6) b)
   (Fin.castLE (by decide:4≤6) c) (Fin.castLE (by decide:5≤6) d) e

end StrausWilf
