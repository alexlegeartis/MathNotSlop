import Wythoff

open Wythoff

#eval (List.range 10).map pairAt
#eval (List.range 5).map fun x => (List.range 5).map (G x)

-- A padded representation of (1,0), with unequal input lengths.
#eval final (scan [true, false, false] [])
#eval (List.range 64).all fun x => (List.range 64).all fun y => test x y == recognize x y
#eval let p := pairAt (10^100 + 17)
      (recognize p.1 p.2, recognize p.2 p.1, recognize p.1 (p.2+1))
