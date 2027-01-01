import Phase
import Taylor

namespace ASR
theorem sinc0 : |Real.sin (phase (0) (0) center) - ((0:ℝ)/1)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc0 : |Real.cos (phase (0) (0) center) - ((1:ℝ)/1)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc1 : |Real.sin (phase (2) (0) center) - ((7925756667:ℝ)/10000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc1 : |Real.cos (phase (2) (0) center) - ((30488678741:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc2 : |Real.sin (phase (4) (0) center) - ((96658339521:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc2 : |Real.cos (phase (4) (0) center) - ((-25635237489:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc3 : |Real.sin (phase (4) (2) center) - ((5777295251:ℝ)/6250000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc3 : |Real.cos (phase (4) (2) center) - ((-38150387327:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc4 : |Real.sin (phase (6) (2) center) - ((13064201489:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc4 : |Real.cos (phase (6) (2) center) - ((-48263098113:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc5 : |Real.sin (phase (1) (-2) center) - ((799064689:ℝ)/2500000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc5 : |Real.cos (phase (1) (-2) center) - ((47377191233:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc6 : |Real.sin (phase (1) (0) center) - ((44171621273:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc6 : |Real.cos (phase (1) (0) center) - ((2803608841:ℝ)/3125000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc7 : |Real.sin (phase (-4) (-4) center) - ((-43301270249:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc7 : |Real.cos (phase (-4) (-4) center) - ((-49999999793:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc8 : |Real.sin (phase (-2) (-4) center) - ((-92436723879:ℝ)/100000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc8 : |Real.cos (phase (-2) (-4) center) - ((19075193829:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc9 : |Real.sin (phase (0) (-4) center) - ((-3266050329:ℝ)/12500000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc9 : |Real.cos (phase (0) (-4) center) - ((603288727:ℝ)/625000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem sinc10 : |Real.sin (phase (0) (-2) center) - ((-6589578591:ℝ)/50000000000)| ≤ (1:ℝ)/10^10 := by
  apply sin_cert
  · norm_num [phase,center]
  · norm_num [sinP,phase,center]
theorem cosc10 : |Real.cos (phase (0) (-2) center) - ((19825548987:ℝ)/20000000000)| ≤ (1:ℝ)/10^10 := by
  apply cos_cert
  · norm_num [phase,center]
  · norm_num [cosP,phase,center]
theorem center_bounds :
    ‖F center‖ ≤ (1:ℝ)/10^8 ∧
    |-228/100*d11 center+424/100*d21 center-1| ≤ (1:ℝ)/25 ∧
    |-228/100*d12 center+424/100*d22 center| ≤ (1:ℝ)/25 ∧
    |286/100*d11 center-564/100*d21 center| ≤ (1:ℝ)/25 ∧
    |286/100*d12 center-564/100*d22 center-1| ≤ (1:ℝ)/25 := by
  have hsin0 := abs_le.mp sinc0
  have hcos0 := abs_le.mp cosc0
  have hsin1 := abs_le.mp sinc1
  have hcos1 := abs_le.mp cosc1
  have hsin2 := abs_le.mp sinc2
  have hcos2 := abs_le.mp cosc2
  have hsin3 := abs_le.mp sinc3
  have hcos3 := abs_le.mp cosc3
  have hsin4 := abs_le.mp sinc4
  have hcos4 := abs_le.mp cosc4
  have hsin5 := abs_le.mp sinc5
  have hcos5 := abs_le.mp cosc5
  have hsin6 := abs_le.mp sinc6
  have hcos6 := abs_le.mp cosc6
  have hsin7 := abs_le.mp sinc7
  have hcos7 := abs_le.mp cosc7
  have hsin8 := abs_le.mp sinc8
  have hcos8 := abs_le.mp cosc8
  have hsin9 := abs_le.mp sinc9
  have hcos9 := abs_le.mp cosc9
  have hsin10 := abs_le.mp sinc10
  have hcos10 := abs_le.mp cosc10
  rw [norm_le_iff]
  dsimp [F,F1,F2,d11,d12,d21,d22]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [hsin0.1, hsin0.2, hcos0.1, hcos0.2, hsin1.1, hsin1.2, hcos1.1, hcos1.2, hsin2.1, hsin2.2, hcos2.1, hcos2.2, hsin3.1, hsin3.2, hcos3.1, hcos3.2, hsin4.1, hsin4.2, hcos4.1, hcos4.2, hsin5.1, hsin5.2, hcos5.1, hcos5.2, hsin6.1, hsin6.2, hcos6.1, hcos6.2, hsin7.1, hsin7.2, hcos7.1, hcos7.2, hsin8.1, hsin8.2, hcos8.1, hcos8.2, hsin9.1, hsin9.2, hcos9.1, hcos9.2, hsin10.1, hsin10.2, hcos10.1, hcos10.2]
end ASR
