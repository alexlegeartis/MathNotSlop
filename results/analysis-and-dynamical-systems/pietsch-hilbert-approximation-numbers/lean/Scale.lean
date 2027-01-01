import Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Pietsch
noncomputable section
open scoped Cardinal
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma app_zero_operator (n:ℕ):app (0:X→L[𝕜] Y) n=0:=
  le_antisymm (by simpa using app_le_norm (0:X→L[𝕜] Y) n) (app_nonneg _ _)

lemma rank_scale_le (c:𝕜)(F:X→L[𝕜] Y):
    LinearMap.rank (c•F).toLinearMap ≤ LinearMap.rank F.toLinearMap:=by
  change Module.rank 𝕜 (LinearMap.range (c•F.toLinearMap)) ≤ Module.rank 𝕜 (LinearMap.range F.toLinearMap)
  exact Submodule.rank_mono (LinearMap.range_smul_le_range F.toLinearMap c)

lemma app_smul_le (c:𝕜)(S:X→L[𝕜] Y)(n:ℕ):
    app (c•S) n≤‖c‖*app S n:=by
  by_cases E:c=0
  · simp [E,app_zero_operator]
  have C:0<‖c‖:=norm_pos_iff.mpr E
  have H:app (c•S) n/‖c‖≤app S n:=by
    apply le_csInf (residual_nonempty S n)
    intro r hr
    obtain ⟨F,hF,rfl⟩:=hr
    apply (div_le_iff₀ C).mpr
    calc
      _≤‖c•S-c•F‖:=app_le_residual _ _ n ((rank_scale_le c F).trans hF)
      _=‖c‖*‖S-F‖:=by rw [←smul_sub,norm_smul]
      _=_:=mul_comm _ _
  exact (by simpa [mul_comm] using (div_le_iff₀ C).mp H)

theorem app_smul (c:𝕜)(S:X→L[𝕜] Y)(n:ℕ):
    app (c•S) n=‖c‖*app S n:=by
  by_cases E:c=0
  · simp [E,app_zero_operator]
  have C:0<‖c‖:=norm_pos_iff.mpr E
  have H:=app_smul_le c⁻¹ (c•S) n
  rw [inv_smul_smul₀ E,norm_inv,←div_eq_inv_mul] at H
  exact le_antisymm (app_smul_le c S n) (by simpa [mul_comm] using (le_div_iff₀ C).mp H)

/-- The prior Ullrich formalization used ratios over nonzero maps instead
of contractions. The two definitions agree, including trivial domain
or codomain and empty ratio sets. -/
def ratioSet (S:X→L[𝕜] Y)(n:ℕ):Set ℝ:=
  {r | ∃ (A:L2 𝕜→L[𝕜] X) (B:Y→L[𝕜] L2 𝕜),
       A≠0 ∧ B≠0 ∧ r=app (B.comp (S.comp A)) n/(‖B‖*‖A‖)}
def ratioHilb (S:X→L[𝕜] Y)(n:ℕ):ℝ:=sSup (ratioSet S n)

/-- Normalize both factor maps. No compactness or nontriviality of the
abstract Banach spaces is assumed. -/
lemma ratio_le_hilb (S:X→L[𝕜] Y)(n:ℕ)(A:L2 𝕜→L[𝕜] X)(B:Y→L[𝕜] L2 𝕜)
    (HA:A≠0)(HB:B≠0):
    app (B.comp (S.comp A)) n/(‖B‖*‖A‖)≤hilb S n:=by
  let a:𝕜:=((‖A‖⁻¹:ℝ):𝕜)
  let b:𝕜:=((‖B‖⁻¹:ℝ):𝕜)
  have A0:0<‖A‖:=norm_pos_iff.mpr HA
  have B0:0<‖B‖:=norm_pos_iff.mpr HB
  have na:‖a‖=‖A‖⁻¹:=by
    dsimp [a]
    rw [RCLike.norm_ofReal,abs_of_nonneg (inv_nonneg.mpr A0.le)]
  have nb:‖b‖=‖B‖⁻¹:=by
    dsimp [b]
    rw [RCLike.norm_ofReal,abs_of_nonneg (inv_nonneg.mpr B0.le)]
  have fa:‖a•A‖≤1:=by rw [norm_smul,na,inv_mul_cancel₀ A0.ne']
  have fb:‖b•B‖≤1:=by rw [norm_smul,nb,inv_mul_cancel₀ B0.ne']
  have C:=comp_le_hilb S n (a•A) (b•B) fa fb
  have E:(b•B).comp (S.comp (a•A))=(b*a)•(B.comp (S.comp A)):=by
    ext x
    simp [ContinuousLinearMap.comp_apply,smul_smul,mul_comm]
  rw [E,app_smul,norm_mul,nb,na,←mul_inv,←div_eq_inv_mul] at C
  exact C

lemma ratio_bdd (S:X→L[𝕜] Y)(n:ℕ):BddAbove (ratioSet S n):=by
  refine ⟨hilb S n,?_⟩
  intro r hr
  obtain ⟨A,B,ha,hb,E⟩:=hr
  rw [E]
  exact ratio_le_hilb S n A B ha hb

lemma ratioHilb_nonneg (S:X→L[𝕜] Y)(n:ℕ):0≤ratioHilb S n:=by
  rcases (ratioSet S n).eq_empty_or_nonempty with h|h
  · simp [ratioHilb,h,Real.sSup_empty]
  · obtain ⟨r,hr⟩:=h
    have H:0≤r:=by
      obtain ⟨A,B,ha,hb,rfl⟩:=hr
      exact div_nonneg (app_nonneg _ _) (by positivity)
    exact H.trans (le_csSup (ratio_bdd S n) hr)

theorem hilb_eq_ratio (S:X→L[𝕜] Y)(n:ℕ):hilb S n=ratioHilb S n:=by
  refine le_antisymm ?_ ?_
  · apply csSup_le (comp_nonempty S n)
    intro r hr
    obtain ⟨A,B,ha,hb,E⟩:=hr
    rw [E]
    by_cases A0:A=0
    · simp [A0,app_zero_operator,ratioHilb_nonneg]
    by_cases B0:B=0
    · simp [B0,app_zero_operator,ratioHilb_nonneg]
    have K:0<‖A‖*‖B‖:=mul_pos (norm_pos_iff.mpr A0) (norm_pos_iff.mpr B0)
    have K':0<‖B‖*‖A‖:=by simpa [mul_comm] using K
    have R:‖B‖*‖A‖≤1:=by simpa using mul_le_mul hb ha (norm_nonneg A) zero_le_one
    have L:app (B.comp (S.comp A)) n≤app (B.comp (S.comp A)) n/(‖B‖*‖A‖):=by
      apply (le_div_iff₀ K').mpr
      simpa using mul_le_mul_of_nonneg_left R (app_nonneg _ _)
    exact L.trans (le_csSup (ratio_bdd S n) ⟨A,B,A0,B0,rfl⟩)
  · rcases (ratioSet S n).eq_empty_or_nonempty with h|h
    · simpa [ratioHilb,h,Real.sSup_empty] using hilb_nonneg S n
    · apply csSup_le h
      intro r hr
      obtain ⟨A,B,ha,hb,E⟩:=hr
      rw [E]
      exact ratio_le_hilb S n A B ha hb

end
end Pietsch
