import Compute
namespace ZB
-- Runtime evaluation of the verified recurrence, not a proof of these numerals.
#eval (List.range 13).map (fun n => countRec n 1 1)
end ZB
