import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace BN

theorem cos_seed (x l h : ℝ) (hl0 : 0≤l) (hl : l≤x) (hh : x≤h) (hh1 : h≤1) :
    1-h^2/2-h^4*(5/96) ≤ Real.cos x ∧
      Real.cos x ≤ 1-l^2/2+h^4*(5/96) := by
  have hx0 : 0≤x := le_trans hl0 hl
  have hx1 : |x|≤1 := by rw [abs_of_nonneg hx0]; linarith
  have B := Real.cos_bound hx1
  rw [abs_of_nonneg hx0] at B
  obtain ⟨B1,B2⟩ := abs_le.mp B
  have P1 := pow_le_pow_left₀ hl0 hl 2
  have P2 := pow_le_pow_left₀ hx0 hh 2
  have P3 := pow_le_pow_left₀ hx0 hh 4
  constructor <;> linarith

theorem cos_double_interval (x l h l' h' : ℝ)
    (hl0 : 0≤l) (H : l≤Real.cos x ∧ Real.cos x≤h)
    (hl : l'≤2*l^2-1) (hh : 2*h^2-1≤h') :
    l'≤Real.cos (2*x) ∧ Real.cos (2*x)≤h' := by
  have hx0 := le_trans hl0 H.1
  have H1 := pow_le_pow_left₀ hl0 H.1 2
  have H2 := pow_le_pow_left₀ hx0 H.2 2
  rw [Real.cos_two_mul]
  constructor <;> linarith

theorem cos2_bounds : (2103/2500 : ℝ) < Real.cos (2*Real.pi/11) ∧ Real.cos (2*Real.pi/11) < (8413/10000 : ℝ) := by
  let u : ℝ := 2*Real.pi/(11*128)
  have ul : (392699/88000000 : ℝ)≤u := by dsimp [u]; linarith [Real.pi_gt_d6]
  have uh : u≤(3141593/704000000 : ℝ) := by dsimp [u]; linarith [Real.pi_lt_d6]
  have H := cos_seed u (392699/88000000 : ℝ) (3141593/704000000 : ℝ) (by norm_num) ul uh (by norm_num)
  have H0 : (99999004307059/100000000000000 : ℝ)≤Real.cos u ∧ Real.cos u≤(6249937769489/6250000000000 : ℝ) := ⟨le_trans (by norm_num) H.1, le_trans H.2 (by norm_num)⟩
  have H1a := cos_double_interval u (99999004307059/100000000000000 : ℝ) (6249937769489/6250000000000 : ℝ) (1562437769501/1562500000000 : ℝ) (24999004316781/25000000000000 : ℝ) (by norm_num) H0 (by norm_num) (by norm_num)
  have H1 : (1562437769501/1562500000000 : ℝ)≤Real.cos (2*u) ∧ Real.cos (2*u)≤(24999004316781/25000000000000 : ℝ) := by
    convert H1a using 2 <;> ring
  have H2a := cos_double_interval (2*u) (1562437769501/1562500000000 : ℝ) (24999004316781/25000000000000 : ℝ) (49992034654751/50000000000000 : ℝ) (4999203469287/5000000000000 : ℝ) (by norm_num) H1 (by norm_num) (by norm_num)
  have H2 : (49992034654751/50000000000000 : ℝ)≤Real.cos (4*u) ∧ Real.cos (4*u)≤(4999203469287/5000000000000 : ℝ) := by
    convert H2a using 2 <;> ring
  have H3a := cos_double_interval (4*u) (49992034654751/50000000000000 : ℝ) (4999203469287/5000000000000 : ℝ) (19987256462749/20000000000000 : ℝ) (1998725652373/2000000000000 : ℝ) (by norm_num) H2 (by norm_num) (by norm_num)
  have H3 : (19987256462749/20000000000000 : ℝ)≤Real.cos (8*u) ∧ Real.cos (8*u)≤(1998725652373/2000000000000 : ℝ) := by
    convert H3a using 2 <;> ring
  have H4a := cos_double_interval (8*u) (19987256462749/20000000000000 : ℝ) (1998725652373/2000000000000 : ℝ) (1994904209077/2000000000000 : ℝ) (49872605836347/50000000000000 : ℝ) (by norm_num) H3 (by norm_num) (by norm_num)
  have H4 : (1994904209077/2000000000000 : ℝ)≤Real.cos (16*u) ∧ Real.cos (16*u)≤(49872605836347/50000000000000 : ℝ) := by
    convert H4a using 2 <;> ring
  have H5a := cos_double_interval (16*u) (1994904209077/2000000000000 : ℝ) (49872605836347/50000000000000 : ℝ) (12372767521207/12500000000000 : ℝ) (98982145032611/100000000000000 : ℝ) (by norm_num) H4 (by norm_num) (by norm_num)
  have H5 : (12372767521207/12500000000000 : ℝ)≤Real.cos (32*u) ∧ Real.cos (32*u)≤(98982145032611/100000000000000 : ℝ) := by
    convert H5a using 2 <;> ring
  have H6a := cos_double_interval (32*u) (12372767521207/12500000000000 : ℝ) (98982145032611/100000000000000 : ℝ) (23987320362827/25000000000000 : ℝ) (95949300705137/100000000000000 : ℝ) (by norm_num) H5 (by norm_num) (by norm_num)
  have H6 : (23987320362827/25000000000000 : ℝ)≤Real.cos (64*u) ∧ Real.cos (64*u)≤(95949300705137/100000000000000 : ℝ) := by
    convert H6a using 2 <;> ring
  have H7a := cos_double_interval (64*u) (23987320362827/25000000000000 : ℝ) (95949300705137/100000000000000 : ℝ) (42062646110223/50000000000000 : ℝ) (84125366116097/100000000000000 : ℝ) (by norm_num) H6 (by norm_num) (by norm_num)
  have H7 : (42062646110223/50000000000000 : ℝ)≤Real.cos (128*u) ∧ Real.cos (128*u)≤(84125366116097/100000000000000 : ℝ) := by
    convert H7a using 2 <;> ring
  have he : 128*u = 2*Real.pi/11 := by dsimp [u]; ring
  rw [he] at H7
  exact ⟨lt_of_lt_of_le (by norm_num : (2103/2500 : ℝ) < (42062646110223/50000000000000 : ℝ)) H7.1, lt_of_le_of_lt H7.2 (by norm_num : (84125366116097/100000000000000 : ℝ) < (8413/10000 : ℝ))⟩

theorem cos3_bounds : (1637/2500 : ℝ) < Real.cos (3*Real.pi/11) ∧ Real.cos (3*Real.pi/11) < (6549/10000 : ℝ) := by
  let u : ℝ := 3*Real.pi/(11*128)
  have ul : (1178097/176000000 : ℝ)≤u := by dsimp [u]; linarith [Real.pi_gt_d6]
  have uh : u≤(9424779/1408000000 : ℝ) := by dsimp [u]; linarith [Real.pi_lt_d6]
  have H := cos_seed u (1178097/176000000 : ℝ) (9424779/1408000000 : ℝ) (by norm_num) ul uh (by norm_num)
  have H0 : (49998879842537/50000000000000 : ℝ)≤Real.cos u ∧ Real.cos u≤(99997759707413/100000000000000 : ℝ) := ⟨le_trans (by norm_num) H.1, le_trans H.2 (by norm_num)⟩
  have H1a := cos_double_interval u (49998879842537/50000000000000 : ℝ) (99997759707413/100000000000000 : ℝ) (24997759710169/25000000000000 : ℝ) (99991038930031/100000000000000 : ℝ) (by norm_num) H0 (by norm_num) (by norm_num)
  have H1 : (24997759710169/25000000000000 : ℝ)≤Real.cos (2*u) ∧ Real.cos (2*u)≤(99991038930031/100000000000000 : ℝ) := by
    convert H1a using 2 <;> ring
  have H2a := cos_double_interval (2*u) (24997759710169/25000000000000 : ℝ) (99991038930031/100000000000000 : ℝ) (99964156968751/100000000000000 : ℝ) (4998207866307/5000000000000 : ℝ) (by norm_num) H1 (by norm_num) (by norm_num)
  have H2 : (99964156968751/100000000000000 : ℝ)≤Real.cos (4*u) ∧ Real.cos (4*u)≤(4998207866307/5000000000000 : ℝ) := by
    convert H2a using 2 <;> ring
  have H3a := cos_double_interval (4*u) (99964156968751/100000000000000 : ℝ) (4998207866307/5000000000000 : ℝ) (99856653569461/100000000000000 : ℝ) (49928327499253/50000000000000 : ℝ) (by norm_num) H2 (by norm_num) (by norm_num)
  have H3 : (99856653569461/100000000000000 : ℝ)≤Real.cos (8*u) ∧ Real.cos (8*u)≤(49928327499253/50000000000000 : ℝ) := by
    convert H3a using 2 <;> ring
  have H4a := cos_double_interval (8*u) (99856653569461/100000000000000 : ℝ) (49928327499253/50000000000000 : ℝ) (49713512620913/50000000000000 : ℝ) (49713515474907/50000000000000 : ℝ) (by norm_num) H3 (by norm_num) (by norm_num)
  have H4 : (49713512620913/50000000000000 : ℝ)≤Real.cos (16*u) ∧ Real.cos (16*u)≤(49713515474907/50000000000000 : ℝ) := by
    convert H4a using 2 <;> ring
  have H5a := cos_double_interval (16*u) (49713512620913/50000000000000 : ℝ) (49713515474907/50000000000000 : ℝ) (48857333484387/50000000000000 : ℝ) (48857344834953/50000000000000 : ℝ) (by norm_num) H4 (by norm_num) (by norm_num)
  have H5 : (48857333484387/50000000000000 : ℝ)≤Real.cos (32*u) ∧ Real.cos (32*u)≤(48857344834953/50000000000000 : ℝ) := by
    convert H5a using 2 <;> ring
  have H6a := cos_double_interval (32*u) (48857333484387/50000000000000 : ℝ) (48857344834953/50000000000000 : ℝ) (5685195176023/6250000000000 : ℝ) (90963211545721/100000000000000 : ℝ) (by norm_num) H5 (by norm_num) (by norm_num)
  have H6 : (5685195176023/6250000000000 : ℝ)≤Real.cos (64*u) ∧ Real.cos (64*u)≤(90963211545721/100000000000000 : ℝ) := by
    convert H6a using 2 <;> ring
  have H7a := cos_double_interval (64*u) (5685195176023/6250000000000 : ℝ) (90963211545721/100000000000000 : ℝ) (511607767579/781250000000 : ℝ) (8185764636779/12500000000000 : ℝ) (by norm_num) H6 (by norm_num) (by norm_num)
  have H7 : (511607767579/781250000000 : ℝ)≤Real.cos (128*u) ∧ Real.cos (128*u)≤(8185764636779/12500000000000 : ℝ) := by
    convert H7a using 2 <;> ring
  have he : 128*u = 3*Real.pi/11 := by dsimp [u]; ring
  rw [he] at H7
  exact ⟨lt_of_lt_of_le (by norm_num : (1637/2500 : ℝ) < (511607767579/781250000000 : ℝ)) H7.1, lt_of_le_of_lt H7.2 (by norm_num : (8185764636779/12500000000000 : ℝ) < (6549/10000 : ℝ))⟩

noncomputable def leftI : ℝ := -Real.cos (2*Real.pi/11)
noncomputable def rightI : ℝ := -Real.cos (3*Real.pi/11)
noncomputable def x0 : ℝ := -(8412/10000)
noncomputable def x1 : ℝ := x0+1/100000000

theorem leftI_bounds : -(8413/10000 : ℝ)<leftI ∧ leftI< -(8412/10000 : ℝ) := by
  unfold leftI
  constructor <;> linarith [cos2_bounds.1,cos2_bounds.2]

theorem rightI_bounds : -(6549/10000 : ℝ)<rightI ∧ rightI< -(6548/10000 : ℝ) := by
  unfold rightI
  constructor <;> linarith [cos3_bounds.1,cos3_bounds.2]

theorem I_order : leftI≤x0 ∧ x0<x1 ∧ x1≤rightI := by
  unfold x1 x0
  constructor
  · linarith [leftI_bounds.2]
  · constructor
    · norm_num
    · linarith [rightI_bounds.1]

#print axioms cos2_bounds
#print axioms cos3_bounds
end BN
