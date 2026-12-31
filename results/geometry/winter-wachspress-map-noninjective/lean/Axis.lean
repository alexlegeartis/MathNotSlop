import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Set
namespace WinterW

def eta : ℝ := 1/100
def hi : ℝ := 1+eta
def L (y:ℝ):ℝ:=1/(hi-y)
def M (y:ℝ):ℝ:=1/(hi+y)
def wa (y:ℝ):ℝ:=(L y+M y)/2*((2+eta)*L y+eta*M y)
def wb (y:ℝ):ℝ:=(L y+M y)/2*(eta*L y+(2+eta)*M y)
def we (y:ℝ):ℝ:=2*eta*(2+eta)*(L y)^3
def wf (y:ℝ):ℝ:=2*eta*(2+eta)*(M y)^3
def W (y:ℝ):ℝ:=2*wa y+2*wb y+we y+wf y
def z (y:ℝ):ℝ:=(wb y/4+we y-wf y)/W y

lemma eta_pos:0<eta:=by norm_num [eta]
lemma hi_gt:1<hi:=by norm_num [hi,eta]
lemma L_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<L y:=by
  unfold L
  exact one_div_pos.mpr (sub_pos.mpr hy.2)
lemma M_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<M y:=by
  unfold M
  have H:0<hi+y:=by linarith [hy.1]
  positivity

lemma wa_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<wa y:=by
  have hL:=L_pos hy
  have hM:=M_pos hy
  have he:=eta_pos
  unfold wa
  positivity

lemma wb_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<wb y:=by
  have hL:=L_pos hy
  have hM:=M_pos hy
  have he:=eta_pos
  unfold wb
  positivity

lemma we_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<we y:=by
  have hL:=L_pos hy
  have he:=eta_pos
  unfold we
  positivity

lemma wf_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<wf y:=by
  have hM:=M_pos hy
  have he:=eta_pos
  unfold wf
  positivity

lemma W_pos {y:ℝ}(hy:y∈Ioo (-hi) hi):0<W y:=by
  have ha:=wa_pos hy
  have hb:=wb_pos hy
  have he:=we_pos hy
  have hf:=wf_pos hy
  unfold W
  positivity

lemma continuous_L : ContinuousOn L (Ioo (-hi) hi):=by
  unfold L
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun y hy=>ne_of_gt (sub_pos.mpr hy.2))

lemma continuous_M : ContinuousOn M (Ioo (-hi) hi):=by
  unfold M
  exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
    (fun y hy=>ne_of_gt (by linarith [hy.1]))

lemma continuous_wa : ContinuousOn wa (Ioo (-hi) hi):=by
  unfold wa
  exact ((continuous_L.add continuous_M).div_const 2).mul
    ((continuousOn_const.mul continuous_L).add (continuousOn_const.mul continuous_M))
lemma continuous_wb : ContinuousOn wb (Ioo (-hi) hi):=by
  unfold wb
  exact ((continuous_L.add continuous_M).div_const 2).mul
    ((continuousOn_const.mul continuous_L).add (continuousOn_const.mul continuous_M))
lemma continuous_we : ContinuousOn we (Ioo (-hi) hi):=by
  unfold we
  exact continuousOn_const.mul (continuous_L.pow 3)
lemma continuous_wf : ContinuousOn wf (Ioo (-hi) hi):=by
  unfold wf
  exact continuousOn_const.mul (continuous_M.pow 3)
lemma continuous_W : ContinuousOn W (Ioo (-hi) hi):=by
  unfold W
  exact ((((continuousOn_const.mul continuous_wa).add (continuousOn_const.mul continuous_wb)).add continuous_we).add continuous_wf)

theorem continuous_z : ContinuousOn z (Ioo (-hi) hi):=by
  unfold z
  exact (((continuous_wb.div_const 4).add continuous_we).sub continuous_wf).div continuous_W
    (fun y hy=>ne_of_gt (W_pos hy))

theorem exact_reversal_values :
    z (-1/2)=3053957267/43274784008 ∧ z (1/2)=2235608067/43274784008:=by
  norm_num [z,W,wa,wb,we,wf,L,M,hi,eta]

lemma left_low:z (-1)<(1:ℝ)/16:=by
  norm_num [z,W,wa,wb,we,wf,L,M,hi,eta]
lemma mid_high:(1:ℝ)/16<z (-1/2):=by
  rw [exact_reversal_values.1]
  norm_num
lemma mid_low:z (1/2)<(1:ℝ)/16:=by
  rw [exact_reversal_values.2]
  norm_num
lemma right_high:(1:ℝ)/16<z 1:=by
  norm_num [z,W,wa,wb,we,wf,L,M,hi,eta]

/-- IVT at genuine interior axis points only. No boundary extension
hypothesis is needed to obtain three distinct preimages. -/
theorem three_axis_levels :
    ∃ a b c:ℝ,a∈Ioo (-1) (-1/2) ∧ b∈Ioo (-1/2) (1/2) ∧ c∈Ioo (1/2) 1 ∧
      z a=1/16 ∧ z b=1/16 ∧ z c=1/16:=by
  have hdom:Icc (-1:ℝ) 1⊆Ioo (-hi) hi:=by
    intro x hx
    exact ⟨by linarith [hx.1,hi_gt],by linarith [hx.2,hi_gt]⟩
  have r1:Icc (-1:ℝ) (-1/2)⊆Icc (-1) 1:=by
    intro x hx
    exact ⟨hx.1,by linarith [hx.2]⟩
  have r2:Icc (-1/2:ℝ) (1/2)⊆Icc (-1) 1:=by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have r3:Icc (1/2:ℝ) 1⊆Icc (-1) 1:=by
    intro x hx
    exact ⟨by linarith [hx.1],hx.2⟩
  have H1:=intermediate_value_Icc (by norm_num:(-1:ℝ)≤ -1/2) (continuous_z.mono (r1.trans hdom))
  have H2:=intermediate_value_Icc' (by norm_num:(-1/2:ℝ)≤1/2) (continuous_z.mono (r2.trans hdom))
  have H3:=intermediate_value_Icc (by norm_num:(1/2:ℝ)≤1) (continuous_z.mono (r3.trans hdom))
  obtain ⟨a,ha,ha'⟩:=H1 (show (1:ℝ)/16∈Icc (z (-1)) (z (-1/2)) from ⟨left_low.le,mid_high.le⟩)
  obtain ⟨b,hb,hb'⟩:=H2 (show (1:ℝ)/16∈Icc (z (1/2)) (z (-1/2)) from ⟨mid_low.le,mid_high.le⟩)
  obtain ⟨c,hc,hc'⟩:=H3 (show (1:ℝ)/16∈Icc (z (1/2)) (z 1) from ⟨mid_low.le,right_high.le⟩)
  have ha0:a≠ -1:=by intro he;rw [he] at ha'; exact (ne_of_lt left_low) ha'
  have ha1:a≠ -1/2:=by intro he;rw [he] at ha';exact (ne_of_gt mid_high) ha'
  have hb0:b≠ -1/2:=by intro he;rw [he] at hb';exact (ne_of_gt mid_high) hb'
  have hb1:b≠1/2:=by intro he;rw [he] at hb';exact (ne_of_lt mid_low) hb'
  have hc0:c≠1/2:=by intro he;rw [he] at hc';exact (ne_of_lt mid_low) hc'
  have hc1:c≠1:=by intro he;rw [he] at hc';exact (ne_of_gt right_high) hc'
  exact ⟨a,b,c,⟨lt_of_le_of_ne ha.1 (Ne.symm ha0),lt_of_le_of_ne ha.2 ha1⟩,
    ⟨lt_of_le_of_ne hb.1 (Ne.symm hb0),lt_of_le_of_ne hb.2 hb1⟩,
    ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0),lt_of_le_of_ne hc.2 hc1⟩,ha',hb',hc'⟩

#print axioms exact_reversal_values
#print axioms continuous_z
#print axioms three_axis_levels
end WinterW
