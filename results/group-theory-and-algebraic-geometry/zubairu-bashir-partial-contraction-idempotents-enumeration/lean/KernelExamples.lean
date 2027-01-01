import Compute
namespace ZB
theorem count0_example : countRec 0 1 1=1 := by decide +kernel
theorem count1_example : countRec 1 1 1=2 := by decide +kernel
theorem count2_example : countRec 2 1 1=6 := by decide +kernel
end ZB
namespace ZB
theorem count3_example : countRec 3 1 1=21 := by decide +kernel
theorem count4_example : countRec 4 1 1=74 := by decide +kernel
theorem count5_example : countRec 5 1 1=262 := by decide +kernel
end ZB
