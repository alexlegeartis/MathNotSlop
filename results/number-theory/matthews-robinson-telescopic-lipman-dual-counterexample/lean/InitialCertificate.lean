import Data
namespace MR
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
theorem initial_zero : row 0 0=0 := by decide
theorem initial_witness : ∀ r:R,r.val+77*row 0 r=80*witB r+140*witC r+245*witD r:=by decide
theorem closed77 : ∀ r:R,row 0 (res (r.val+77))≤row 0 r+(r.val+77)/77:=by decide
theorem closed80 : ∀ r:R,row 0 (res (r.val+80))≤row 0 r+(r.val+80)/77:=by decide
theorem closed140 : ∀ r:R,row 0 (res (r.val+140))≤row 0 r+(r.val+140)/77:=by decide
theorem closed245 : ∀ r:R,row 0 (res (r.val+245))≤row 0 r+(r.val+245)/77:=by decide
theorem initial_gap_bound : ∀ r:R,r.val+77*(row 0 r-1)≤1383:=by decide
theorem gap_1383 : ¬ row 0 (res 1383)≤1383/77:=by decide
theorem symmetry_heights : ∀ r:R,row 0 r + row 0 (res (1383-r.val))=(1383-r.val)/77+1 := by decide
theorem witness49 : row 17 (res 49)≤49/77:=by decide
end
end MR
