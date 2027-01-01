import SmoothConvergence

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
-- For every larger c we exhibit a nonzero compactly supported smooth scalar function
-- whose actual weak gradient violates the proposed larger constant. No measure-only witness.
lemma smooth_sharp (had : HadamardBound n) (ball : BallVolume n) (bf : BallFormula n)
    (lew : LewisChange n) (polar : PolarFormula n) (acl : NoFlatDirections n)
    (lip : LipSobolev n) (moll : MollifierSequence n) (hn : 2≤n)
    {p : ℝ} (hp : 2≤p) {c : ℝ} (hc : coefficient n p < c) :
    ∃ (f : V n → ℝ) (g : V n → V n), Sobolev p f g ∧ NZ f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      SI g p ^ (-(1/(n:ℝ))) < c * GD volume g p ^ (1/((n:ℝ)*p)) := by
  have hn0 : 0<n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0,hn0⟩⟩
  have hp0 : 0<p := by linarith
  have hp1 : 1≤p := by linarith
  have ht := tent_sobolev lip hp1
  have hNZ : NZ (tent : V n → ℝ) := tent_nz
  have hspan := gradient_spans acl hp1 ht hNZ
  have ⟨hkv,hSI⟩ := polar (tg (n:=n)) p hp1 ht.gm ht.gi hspan
  have hSIpos : 0<SI ((tg (n:=n)) : V n→V n) p := by rw [hSI]; positivity
  have hpEq : SI ((tg (n:=n)) : V n→V n) p ^ (-(1/(n:ℝ))) = coefficient n p * GD volume (tg (n:=n)) p ^ (1/((n:ℝ)*p)) := by
    rcases eq_or_lt_of_le hp with he|hl
    · subst p; exact p2_equality bf lew polar acl hn ht hNZ
    · exact (tent_equality ball lip polar acl hn hl).2.2
  have hDpos : 0<GD volume ((tg (n:=n)) : V n→V n) p := by
    by_contra! h
    have hz := le_antisymm h (GD_nonneg volume (tg (n:=n)) p)
    have he : (1/((n:ℝ)*p)) ≠ 0 := by positivity
    rw [hz,Real.zero_rpow he,mul_zero] at hpEq
    exact (Real.rpow_pos_of_pos hSIpos _).ne' hpEq
  obtain ⟨F,G,hFG,hFnonzero,hGlim⟩ := moll p hp1 tent (tg (n:=n)) ht hNZ tent_lipschitz
    (fun x hx=>⟨tent_support1 x hx,tg_support1 x hx⟩) tg_norm_bound
  have hG : ∀ k, BoundedGrad (G k) := fun k => (hFG k).2.2.2
  have hGi : ∀ k, Integrable (weight (G k) p) volume := fun k => (hFG k).1.gi
  have hA := (SI_tent_tendsto hG lip hp1 hn0 hGi hGlim).rpow_const (p:= -(1/(n:ℝ))) (Or.inl hSIpos.ne')
  have hB := ((GD_tendsto had hG tg_bounded hp0 hGlim).rpow_const (Or.inr (by positivity : 0≤1/((n:ℝ)*p)))).const_mul c
  have hstrict : SI ((tg (n:=n)) : V n→V n) p ^ (-(1/(n:ℝ))) < c * GD volume (tg (n:=n)) p ^ (1/((n:ℝ)*p)) := by
    rw [hpEq]; exact mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hDpos _)
  have he := hA.eventually_lt hB hstrict
  obtain ⟨k,hk,hknz⟩ := (he.and hFnonzero).exists
  exact ⟨F k,G k,(hFG k).1,hknz,(hFG k).2.1,(hFG k).2.2.1,hk⟩

end Haddad
