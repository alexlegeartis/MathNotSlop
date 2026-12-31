import RowUpper
import RowBlocks
import FactorialRate
import LimitAux

namespace DY
open Filter Topology
noncomputable section

def aRow (s:ℕ) : ℕ := countGood (alphaEdges s 2)
def growthC : ℝ := Real.log (27/4:ℝ)
def blockFactor (m:ℕ) : ℕ := (3*m).choose (2*m) * (6*m).choose (2*m)
def blockSize (B s:ℕ) : ℕ := s/(3*(B+3))

theorem blockFactor_pos (m:ℕ) : 0<blockFactor m := by
  unfold blockFactor
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem blockSize_feasible (B s:ℕ) : (B+3)*(3*blockSize B s)≤s := by
  unfold blockSize
  have hh:=Nat.div_mul_le_self s (3*(B+3))
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

theorem block_finite (B s:ℕ) (hs:0<s) :
    (blockFactor (blockSize B s))^B≤aRow s := by
  have h:=finite_block_lower s B (3*blockSize B s) (2*blockSize B s) hs
    (blockSize_feasible B s) (by omega)
  have he:2*(3*blockSize B s)=6*blockSize B s:=by ring
  rw [he] at h
  simpa [blockFactor,aRow] using h

theorem blockSize_atTop (B:ℕ) : Tendsto (blockSize B) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro n
  refine ⟨n*(3*(B+3)),?_⟩
  intro s h
  exact (Nat.le_div_iff_mul_le (by positivity : 0<3*(B+3))).2 h

theorem blockSize_ratio (B:ℕ) :
    Tendsto (fun s:ℕ=>3*(blockSize B s:ℝ)/(s:ℝ)) atTop (𝓝 (1/((B:ℝ)+3))) := by
  let d:ℕ:=3*(B+3)
  have hd:0<d:=by dsimp [d]; positivity
  have he:=tendsto_mod_div_atTop_nhds_zero_nat (m:=d) hd
  have hconst:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have hT: Tendsto (fun s:ℕ=>(1-(s%d:ℕ)/(s:ℝ))/((B:ℝ)+3)) atTop (𝓝 (1/((B:ℝ)+3))) := by
    simpa using (hconst.sub he).div_const ((B:ℝ)+3)
  apply hT.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hnat: s%d+d*blockSize B s=s:=Nat.mod_add_div s d
  have hreal:=congrArg (fun n:ℕ=>(n:ℝ)) hnat
  push_cast at hreal
  have hde:(d:ℝ)=3*((B:ℝ)+3):=by simp [d]
  rw [hde] at hreal
  have hs':(s:ℝ)≠0:=by positivity
  have hB':(B:ℝ)+3≠0:=by positivity
  field_simp
  nlinarith

theorem rate12 : binomRate 1 2=growthC := by
  unfold binomRate growthC
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  rw [show (27:ℝ)=3^3 by norm_num,show (4:ℝ)=2^2 by norm_num,Real.log_pow,Real.log_pow]
  ring

theorem rate21 : binomRate 2 1=growthC := by
  rw [←rate12]
  unfold binomRate
  ring

theorem rate24 : binomRate 2 4=2*growthC := by
  rw [←rate12]
  unfold binomRate
  norm_num
  have h6:Real.log (6:ℝ)=Real.log 2+Real.log 3:=by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h4:Real.log (4:ℝ)=2*Real.log 2:=by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [h6,h4]
  ring

theorem upper_log_limit :
    Tendsto (fun s:ℕ=>Real.log ((3*s).choose s:ℝ)/(s:ℝ)) atTop (𝓝 growthC) := by
  simpa [rate12] using choose_log_limit 1 2 (by decide) (by decide)

theorem block_log_limit :
    Tendsto (fun m:ℕ=>Real.log (blockFactor m:ℝ)/(3*(m:ℝ))) atTop (𝓝 growthC) := by
  have h3:Tendsto (fun m:ℕ=>Real.log ((3*m).choose (2*m):ℝ)/(m:ℝ)) atTop (𝓝 growthC):=by
    simpa [rate21] using choose_log_limit 2 1 (by decide) (by decide)
  have h6:Tendsto (fun m:ℕ=>Real.log ((6*m).choose (2*m):ℝ)/(m:ℝ)) atTop (𝓝 (2*growthC)):=by
    simpa [rate24] using choose_log_limit 2 4 (by decide) (by decide)
  have hT:= (h3.add h6).div_const (3:ℝ)
  rw [show (growthC+2*growthC)/3=growthC by ring] at hT
  apply hT.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h1:((3*m).choose (2*m):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega : 2*m≤3*m)).ne'
  have h2:((6*m).choose (2*m):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega : 2*m≤6*m)).ne'
  unfold blockFactor
  push_cast
  rw [Real.log_mul h1 h2]
  ring

def rowLog (s:ℕ) : ℝ := Real.log (aRow s:ℝ)/(s:ℝ)
def upperLog (s:ℕ) : ℝ := Real.log ((3*s).choose s:ℝ)/(s:ℝ)
def lowerLog (B s:ℕ) : ℝ := Real.log ((blockFactor (blockSize B s):ℝ)^B)/(s:ℝ)
def limitB (B:ℕ) : ℝ := growthC*(1/((B:ℝ)+3))*(B:ℝ)

theorem limitB_tends : Tendsto limitB atTop (𝓝 growthC) := by
  have hT:= (tendsto_natCast_div_add_atTop (3:ℝ)).const_mul growthC
  rw [mul_one] at hT
  apply hT.congr
  intro B
  unfold limitB
  ring

theorem rowLog_limit : Tendsto rowLog atTop (𝓝 growthC) := by
  apply CombAux.squeezeFamily rowLog upperLog lowerLog limitB growthC
  · exact upper_log_limit
  · filter_upwards [eventually_gt_atTop 0] with s hs
    unfold rowLog upperLog
    have hc:0<(aRow s:ℝ):=by
      exact_mod_cast count_positive (alphaEdges s 2) (alpha_natural s 2 hs)
    have hle:(aRow s:ℝ)≤((3*s).choose s:ℝ):=by exact_mod_cast row_upper s
    exact div_le_div_of_nonneg_right (Real.log_le_log hc hle) (by positivity)
  · intro B
    exact CombAux.block_limit (fun m=>(blockFactor m:ℝ)) growthC B (blockSize B)
      block_log_limit (blockSize_atTop B) (blockSize_ratio B)
  · intro B
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold lowerLog rowLog
    have hc:0<(blockFactor (blockSize B s):ℝ)^B:=by
      exact pow_pos (by exact_mod_cast blockFactor_pos (blockSize B s)) _
    have hle:(blockFactor (blockSize B s):ℝ)^B≤(aRow s:ℝ):=by exact_mod_cast block_finite B s hs
    exact div_le_div_of_nonneg_right (Real.log_le_log hc hle) (by positivity)
  · exact limitB_tends

/-- Entire exact two-row growth-rate companion, unconditional:
all finite counting and logarithmic asymptotics are kernel proved. -/
theorem alpha_two_row_growth :
    Tendsto (fun s:ℕ=>(aRow s:ℝ)^(1/(s:ℝ))) atTop (𝓝 (27/4:ℝ)) := by
  have he:=Real.continuous_exp.continuousAt.tendsto.comp rowLog_limit
  change Tendsto (fun s:ℕ=>Real.exp (rowLog s)) atTop (𝓝 (Real.exp growthC)) at he
  rw [growthC,Real.exp_log (by norm_num : (0:ℝ)<27/4)] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hc:0<(aRow s:ℝ):=by
    exact_mod_cast count_positive (alphaEdges s 2) (alpha_natural s 2 hs)
  rw [Real.rpow_def_of_pos hc]
  unfold rowLog
  congr 1
  ring

end
end DY
