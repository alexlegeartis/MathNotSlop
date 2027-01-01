import Data
namespace MR
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
theorem sum00 : (∑ r:R,row 0 r)=692 := by decide
theorem sum01 : (∑ r:R,row 1 r)=691 := by decide
theorem sum02 : (∑ r:R,row 2 r)=687 := by decide
theorem sum03 : (∑ r:R,row 3 r)=678 := by decide
theorem sum04 : (∑ r:R,row 4 r)=662 := by decide
theorem sum05 : (∑ r:R,row 5 r)=639 := by decide
theorem sum06 : (∑ r:R,row 6 r)=609 := by decide
theorem sum07 : (∑ r:R,row 7 r)=572 := by decide
theorem sum08 : (∑ r:R,row 8 r)=528 := by decide
theorem sum09 : (∑ r:R,row 9 r)=479 := by decide
theorem sum10 : (∑ r:R,row 10 r)=426 := by decide
theorem sum11 : (∑ r:R,row 11 r)=396 := by decide
theorem sum12 : (∑ r:R,row 12 r)=348 := by decide
theorem sum13 : (∑ r:R,row 13 r)=289 := by decide
theorem sum14 : (∑ r:R,row 14 r)=222 := by decide
theorem sum15 : (∑ r:R,row 15 r)=180 := by decide
theorem sum16 : (∑ r:R,row 16 r)=132 := by decide
theorem sum17 : (∑ r:R,row 17 r)=61 := by decide
end
end MR
