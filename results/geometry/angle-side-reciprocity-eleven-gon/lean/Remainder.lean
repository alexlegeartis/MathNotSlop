import Secant

namespace ASR
theorem remainder (w v : Plane) (hw : ‖w-center‖≤rho) (hv : ‖v-center‖≤rho) :
    ‖F w-F v-R (w-v)‖≤(125/2:ℝ)*rho*‖w-v‖ := by
  rw [norm_le_iff]
  constructor
  · obtain ⟨lo0,hi0⟩ := abs_le.mp (cos_phase (0) (0) w v hw hv)
    obtain ⟨lo1,hi1⟩ := abs_le.mp (cos_phase (2) (0) w v hw hv)
    obtain ⟨lo2,hi2⟩ := abs_le.mp (cos_phase (4) (0) w v hw hv)
    obtain ⟨lo3,hi3⟩ := abs_le.mp (cos_phase (4) (2) w v hw hv)
    obtain ⟨lo4,hi4⟩ := abs_le.mp (cos_phase (6) (2) w v hw hv)
    obtain ⟨lo5,hi5⟩ := abs_le.mp (cos_phase (1) (-2) w v hw hv)
    obtain ⟨lo6,hi6⟩ := abs_le.mp (cos_phase (1) (0) w v hw hv)
    obtain ⟨lo7,hi7⟩ := abs_le.mp (cos_phase (-4) (-4) w v hw hv)
    obtain ⟨lo8,hi8⟩ := abs_le.mp (cos_phase (-2) (-4) w v hw hv)
    obtain ⟨lo9,hi9⟩ := abs_le.mp (cos_phase (0) (-4) w v hw hv)
    obtain ⟨lo10,hi10⟩ := abs_le.mp (cos_phase (0) (-2) w v hw hv)
    rw [abs_le]
    simp only [F,R,Prod.fst_sub,Prod.snd_sub,F1,F2,d11,d12]
    simp only [rad,phase,Prod.fst_sub,Prod.snd_sub] at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    norm_num at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    ring_nf (config := {ifUnchanged := .silent}) at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    constructor <;> linarith only [lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4, lo5, hi5, lo6, hi6, lo7, hi7, lo8, hi8, lo9, hi9, lo10, hi10]
  · obtain ⟨lo0,hi0⟩ := abs_le.mp (sin_phase (0) (0) w v hw hv)
    obtain ⟨lo1,hi1⟩ := abs_le.mp (sin_phase (2) (0) w v hw hv)
    obtain ⟨lo2,hi2⟩ := abs_le.mp (sin_phase (4) (0) w v hw hv)
    obtain ⟨lo3,hi3⟩ := abs_le.mp (sin_phase (4) (2) w v hw hv)
    obtain ⟨lo4,hi4⟩ := abs_le.mp (sin_phase (6) (2) w v hw hv)
    obtain ⟨lo5,hi5⟩ := abs_le.mp (sin_phase (1) (-2) w v hw hv)
    obtain ⟨lo6,hi6⟩ := abs_le.mp (sin_phase (1) (0) w v hw hv)
    obtain ⟨lo7,hi7⟩ := abs_le.mp (sin_phase (-4) (-4) w v hw hv)
    obtain ⟨lo8,hi8⟩ := abs_le.mp (sin_phase (-2) (-4) w v hw hv)
    obtain ⟨lo9,hi9⟩ := abs_le.mp (sin_phase (0) (-4) w v hw hv)
    obtain ⟨lo10,hi10⟩ := abs_le.mp (sin_phase (0) (-2) w v hw hv)
    rw [abs_le]
    simp only [F,R,Prod.fst_sub,Prod.snd_sub,F1,F2,d21,d22]
    simp only [rad,phase,Prod.fst_sub,Prod.snd_sub] at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    norm_num at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    ring_nf (config := {ifUnchanged := .silent}) at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 lo7 hi7 lo8 hi8 lo9 hi9 lo10 hi10 ⊢
    constructor <;> linarith only [lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3, lo4, hi4, lo5, hi5, lo6, hi6, lo7, hi7, lo8, hi8, lo9, hi9, lo10, hi10]
end ASR
