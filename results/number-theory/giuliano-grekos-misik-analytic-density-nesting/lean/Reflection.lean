import PlateauB

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

theorem limsup_reflect {ι : Type*} {l : Filter ι} [NeBot l] {f g : ι→ℝ}
    (hf : ∀ᶠ i in l, 0≤f i ∧ f i≤1) (hg : ∀ᶠ i in l, 0≤g i ∧ g i≤1)
    (hs : Tendsto (fun i => f i+g i) l (𝓝 1)) :
    limsup g l=1-liminf f l := by
  have hL : Lower l f (liminf f l) := (lower_iff hf).mpr le_rfl
  have hU : Upper l g (limsup g l) := (upper_iff hg).mpr le_rfl
  have hu := lower_to_upper_compl hs (liminf f l) hL
  have hh : Upper l g (1-(1-limsup g l)) := by simpa using hU
  have hl := upper_compl_to_lower hs (1-limsup g l) hh
  have h1 := (upper_iff hg).mp hu
  have h2 := (lower_iff hf).mp hl
  linarith

theorem ordinary_compl_tendsto (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) :
    Tendsto (fun n => ordinary C a n+ordinary C (compl a) n) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn =>
    (ordinary_compl C h0 a hn).symm)

theorem Delta_compl_tendsto (C : Clock) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    Tendsto (fun t => Delta C a t+Delta C (compl a) t) posZero (𝓝 1) :=
  (Delta_one_tendsto C hf).congr' (pos_eventually.mono fun t ht => (Delta_compl C a ha t ht).symm)

theorem plateau_reflect (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (d : ℝ) :
    Plateau C (compl a) (1-d) ↔ Plateau C a d := by
  have hh : ∀ n : ℕ, 0<n →
      |ordinary C (compl a) n-(1-d)|=|ordinary C a n-d| := by
    intro n hn
    have hc := ordinary_compl C h0 a hn
    have he : ordinary C (compl a) n-(1-d)=-(ordinary C a n-d) := by linarith
    rw [he,abs_neg]
  constructor <;> intro hp l hl u hul e he M hM <;>
    obtain ⟨y,hy,hwin⟩ := hp l hl u hul e he M hM <;>
    refine ⟨y,hy,fun n hnl hnu => ?_⟩ <;>
    have hpos : 0<n := by
      by_contra! hz
      have hnz : n=0 := by omega
      rw [hnz,h0] at hnl
      exact (not_le_of_gt (mul_pos hl (hM.trans hy))) hnl
  · rw [← hh n hpos]; exact hwin n hnl hnu
  · rw [hh n hpos]; exact hwin n hnl hnu

theorem lower_plateau_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    liminf (Delta C a) posZero=liminf (ordinary C a) atTop ↔
      Plateau C a (liminf (ordinary C a) atTop) := by
  have hO := limsup_reflect (Eventually.of_forall (ordinary_bounds C a ha))
    (Eventually.of_forall (ordinary_bounds C (compl a) (compl_unit a ha))) (ordinary_compl_tendsto C h0 a)
  have hD := limsup_reflect (pos_eventually.mono fun t ht => Delta_bounds C a ha t ht)
    (pos_eventually.mono fun t ht => Delta_bounds C (compl a) (compl_unit a ha) t ht)
    (Delta_compl_tendsto C hf a ha)
  have h := upper_plateau_iff C h0 hf (compl a) (compl_unit a ha)
  rw [hO,hD,plateau_reflect C h0 a] at h
  constructor
  · intro he
    exact h.mp (by rw [he])
  · intro hp
    have he := h.mpr hp
    linarith

theorem ordinary_analytic_lower_ge (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) : liminf (ordinary C a) atTop≤liminf (Delta C a) posZero := by
  have hO := limsup_reflect (Eventually.of_forall (ordinary_bounds C a ha))
    (Eventually.of_forall (ordinary_bounds C (compl a) (compl_unit a ha))) (ordinary_compl_tendsto C h0 a)
  have hD := limsup_reflect (pos_eventually.mono fun t ht => Delta_bounds C a ha t ht)
    (pos_eventually.mono fun t ht => Delta_bounds C (compl a) (compl_unit a ha) t ht)
    (Delta_compl_tendsto C hf a ha)
  have h := ordinary_analytic_upper_le C h0 (compl a) (compl_unit a ha)
  rw [hD,hO] at h
  linarith

end
end Density
