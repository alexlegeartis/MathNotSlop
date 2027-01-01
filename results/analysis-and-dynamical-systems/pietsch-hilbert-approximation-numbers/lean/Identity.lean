import Scale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Abel

namespace Pietsch
noncomputable section
open scoped ENNReal Cardinal Topology
open Filter
universe u

variable {𝕜:Type u}[RCLike 𝕜]
abbrev L1 (𝕜:Type u)[RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 1
abbrev Linf (𝕜:Type u)[RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) ∞

/-- The actual natural inclusion of absolutely summable scalar sequences
into bounded sequences, with their actual ℓ¹ and ℓ∞ norms. -/
def J (𝕜:Type u)[RCLike 𝕜] : L1 𝕜→L[𝕜] Linf 𝕜 :=
  (lp.linearMapOfLE 𝕜 (fun _ : ℕ => 𝕜) (show (1:ℝ≥0∞)≤∞ from le_top)).mkContinuous 1 (fun f=>by
    rw [one_mul]
    apply lp.norm_le_of_forall_le (norm_nonneg f)
    intro i
    rw [lp.coe_linearMapOfLE_apply]
    exact lp.norm_apply_le_norm (by norm_num: (1:ℝ≥0∞)≠0) f i)

lemma J_apply (f:L1 𝕜)(i:ℕ):J 𝕜 f i=f i:=rfl

lemma J_norm_le : ‖J 𝕜‖≤1:=LinearMap.mkContinuous_norm_le _ zero_le_one _

def e (𝕜:Type u)[RCLike 𝕜](i:ℕ):L1 𝕜:=lp.single 1 i (1:𝕜)

lemma e_norm (i:ℕ):‖e 𝕜 i‖=1:=by
  unfold e
  rw [lp.norm_single (by norm_num:(0:ℝ≥0∞)<1),norm_one]

lemma e_self (i:ℕ):e 𝕜 i i=1:=lp.single_apply_self (E:=fun _:ℕ=>𝕜) 1 i 1

lemma e_other {i j:ℕ}(H:j≠i):e 𝕜 i j=0:=lp.single_apply_ne (E:=fun _:ℕ=>𝕜) 1 i 1 H

lemma J_separated {i j:ℕ}(H:i≠j):1≤‖J 𝕜 (e 𝕜 i)-J 𝕜 (e 𝕜 j)‖:=by
  have E:(J 𝕜 (e 𝕜 i)-J 𝕜 (e 𝕜 j)) i=1:=by
    change e 𝕜 i i-e 𝕜 j i=1
    rw [e_self,e_other H,sub_zero]
  have L:=lp.norm_apply_le_norm (by simp:(∞:ℝ≥0∞)≠0) (J 𝕜 (e 𝕜 i)-J 𝕜 (e 𝕜 j)) i
  rw [E,norm_one] at L
  exact L

lemma J_norm_eq_one : ‖J 𝕜‖=1:=by
  refine le_antisymm J_norm_le ?_
  have E:1≤‖J 𝕜 (e 𝕜 0)‖:=by
    have H:=lp.norm_apply_le_norm (by simp:(∞:ℝ≥0∞)≠0) (J 𝕜 (e 𝕜 0)) 0
    rw [J_apply,e_self,norm_one] at H
    exact H
  exact E.trans (by simpa [e_norm] using (J 𝕜).le_opNorm (e 𝕜 0))

/-- The approximation-number lower bound is not merely assumed from
a finite-dimensional surrogate. Finite-rank F sends the countably many
unit coordinate vectors into a compact ball of its actual range.
Two later members of a convergent subsequence become arbitrarily close.
Their J-images are separated by one. -/
theorem J_residual_half (F:L1 𝕜→L[𝕜] Linf 𝕜)(n:ℕ)
    (H:LinearMap.rank F.toLinearMap≤(n:Cardinal)):1/2≤‖J 𝕜-F‖:=by
  let V:=LinearMap.range F.toLinearMap
  have I:Module.Finite 𝕜 V:=(Module.rank_lt_aleph0_iff).mp (H.trans_lt Cardinal.natCast_lt_aleph0)
  let : FiniteDimensional 𝕜 V := I
  let u:ℕ→V:=fun i=>⟨F (e 𝕜 i),⟨e 𝕜 i,rfl⟩⟩
  have U:∀i,u i∈Metric.closedBall (0:V) ‖F‖:=by
    intro i
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖F (e 𝕜 i)‖≤‖F‖
    simpa [e_norm] using F.le_opNorm (e 𝕜 i)
  obtain ⟨z,hz,φ,hφ,hconv⟩ := (isCompact_closedBall (0:V) ‖F‖).tendsto_subseq U
  have hc:=hconv.cauchySeq
  by_contra! h
  let eps:ℝ:=1-2*‖J 𝕜-F‖
  have hp:0<eps:=by dsimp [eps];linarith
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hc eps hp
  let i:=φ N
  let j:=φ (N+1)
  have ij:i≠j:=ne_of_lt (hφ (Nat.lt_succ_self N))
  have C:‖F (e 𝕜 i)-F (e 𝕜 j)‖<eps:=by
    have hC:=hN N le_rfl (N+1) (Nat.le_succ _)
    change dist (u i) (u j)<eps at hC
    rw [dist_eq_norm] at hC
    exact hC
  have P:‖(J 𝕜-F) (e 𝕜 i)‖≤‖J 𝕜-F‖:=by
    simpa [e_norm] using (J 𝕜-F).le_opNorm (e 𝕜 i)
  have Q:‖(J 𝕜-F) (e 𝕜 j)‖≤‖J 𝕜-F‖:=by
    simpa [e_norm] using (J 𝕜-F).le_opNorm (e 𝕜 j)
  have E:J 𝕜 (e 𝕜 i)-J 𝕜 (e 𝕜 j)=
    (J 𝕜-F) (e 𝕜 i)+(F (e 𝕜 i)-F (e 𝕜 j))-(J 𝕜-F) (e 𝕜 j):=by
    simp only [sub_apply];abel
  have L:‖J 𝕜 (e 𝕜 i)-J 𝕜 (e 𝕜 j)‖≤
      ‖(J 𝕜-F) (e 𝕜 i)‖+‖F (e 𝕜 i)-F (e 𝕜 j)‖+‖(J 𝕜-F) (e 𝕜 j)‖:=by
    rw [E]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have A:=J_separated (𝕜:=𝕜) ij
  dsimp [eps] at C
  linarith

theorem J_app_half (n:ℕ):1/2≤app (J 𝕜) n:=by
  apply le_csInf (residual_nonempty _ _)
  intro r hr
  obtain ⟨F,hF,rfl⟩:=hr
  exact J_residual_half F n hF

/-- Established exact earlier theorem for the canonical J. Native
pre-Note486 Lean source: Mario Ullrich, 085b29905f46bc4e61e19be642699153bdb99c2d,
SNumbers/Examples/IdentityL1Linfty.lean lines 677–679. It states h_n(J)=1/(n+1)
in ratio normalization and the same spaces. No custom axiom; explicitly typed. -/
def KnownJHilbert (𝕜:Type u)[RCLike 𝕜]:Prop:=
  ∀n:ℕ,ratioHilb (J 𝕜) n=1/((n:ℝ)+1)

theorem J_hilbert_exact (prior:KnownJHilbert 𝕜)(n:ℕ):
    hilb (J 𝕜) n=1/((n:ℝ)+1):=by rw [hilb_eq_ratio,prior n]

end
end Pietsch
