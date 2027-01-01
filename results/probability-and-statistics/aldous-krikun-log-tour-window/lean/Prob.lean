import Route
import Grid
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter Topology MeasureTheory Metric
open scoped BigOperators
namespace AK
noncomputable section
abbrev Point := GridPoint
abbrev Config (d : ℕ) := Set (Point d)
def Cube (d : ℕ) (s : ℝ) : Set (Point d) := {x | ∀ i, 0≤x i ∧ x i≤s}
def AEvent {d : ℕ} (z : Point d) (m : ℕ) (ell : ℝ) : Set (Config d) := {S | AnchorOK S z m ell}
def CEvent (d : ℕ) (s : ℝ) (m : ℕ) (ell : ℝ) : Set (Config d) := {S | CycleOK (S∩Cube d s) m ell}
def OEvent {d : ℕ} (z : Point d) (m : ℕ) (ell : ℝ) : Set (Config d) := {S | OpenOK S z m ell}
def OccEvent {d : ℕ} (B : Set (Point d)) : Set (Config d) := {S | (S∩B).Nonempty}
def restrictC {d : ℕ} (B : Set (Point d)) (S : Config d) : Config d := S∩B
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
/-- Classical properties of a simple unit-rate Poisson process on the canonical
    counting sigma algebra: measurable enumeration gives the event measurability;
    independent restrictions to disjoint Borel regions and translation invariance.
    `indep` applies to arbitrary measurable configuration events after restriction. -/
structure PPPBasic : Prop where
  anchor_meas : ∀ z m ell, MeasurableSet (AEvent (d:=d) z m ell)
  cycle_meas : ∀ s m ell, MeasurableSet (CEvent d s m ell)
  open_meas : ∀ z m ell, MeasurableSet (OEvent (d:=d) z m ell)
  occ_meas : ∀ B : Set (Point d), MeasurableSet B → MeasurableSet (OccEvent B)
  restrict_meas : ∀ B : Set (Point d), MeasurableSet B → Measurable (restrictC B)
  indep : ∀ (K : ℕ) (B : Fin K → Set (Point d)) (E : Fin K → Set (Config d)),
    (∀ i, MeasurableSet (B i)) → Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, MeasurableSet (E i)) →
    μ.real (⋂ i, (restrictC (B i)) ⁻¹' E i) = ∏ i, μ.real ((restrictC (B i)) ⁻¹' E i)
  stationary : ∀ (z : Point d) m ell, μ.real (AEvent z m ell)=μ.real (AEvent 0 m ell)
def p (m : ℕ) (a : ℝ) : ℝ := μ.real (AEvent (d:=d) 0 m (a*m))
def openP (a : ℝ) (m : ℕ) : ℝ := μ.real (OEvent (d:=d) 0 m (a*m))
def tourP (s : ℝ) (m : ℕ) (a : ℝ) : ℝ := μ.real (CEvent d s m (a*m))
lemma p_nonneg (m : ℕ) (a : ℝ) : 0≤p μ m a := measureReal_nonneg
lemma p_le_one (m : ℕ) (a : ℝ) : p μ m a≤1 := measureReal_le_one
lemma tour_nonneg (s : ℝ) (m : ℕ) (a : ℝ) : 0≤tourP μ s m a := measureReal_nonneg
lemma tour_le_one (s : ℝ) (m : ℕ) (a : ℝ) : tourP μ s m a≤1 := measureReal_le_one
lemma p_mono (m : ℕ) {a b : ℝ} (hab : a≤b) : p μ m a≤p μ m b := by
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro S hs
  exact anchor_mono hs subset_rfl (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
lemma tour_mono (s : ℝ) (m : ℕ) {a b : ℝ} (hab : a≤b) : tourP μ s m a≤tourP μ s m b := by
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro S hs
  exact cycle_mono hs subset_rfl (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
lemma anchor_restrict (z : Point d) (m : ℕ) (ell : ℝ) :
    (restrictC (closedBall z (ell/2))) ⁻¹' AEvent z m ell = AEvent z m ell := by
  ext S
  exact anchor_local.symm
lemma occ_restrict (B : Set (Point d)) : (restrictC B) ⁻¹' OccEvent B = OccEvent B := by
  ext S
  simp [restrictC,OccEvent,inter_assoc]
lemma upper_grid (hPPP : PPPBasic μ) {s a b : ℝ} {m : ℕ}
    (hs : 1≤s) (hm : 0<m) (hb : a*m+2*Real.sqrt d≤b*m) :
    tourP μ s m a ≤ (2:ℝ)^d*s^d*p μ m b := by
  obtain ⟨K,z,hK,hz⟩ := cover_grid d hs
  have hsub : CEvent d s m (a*m) ⊆ ⋃ j, AEvent (z j) m (b*m) := by
    intro S hS
    obtain ⟨j,hj⟩ := cycle_cover hm z (fun x hx => by
      obtain ⟨i,hi⟩ := hz x hx
      exact ⟨i,by rwa [dist_comm]⟩) hS
    exact Set.mem_iUnion.mpr ⟨j,anchor_mono hj subset_rfl hb⟩
  calc
    _ ≤ μ.real (⋃ j, AEvent (z j) m (b*m)) := measureReal_mono hsub
    _ ≤ ∑ j : Fin K, μ.real (AEvent (z j) m (b*m)) := measureReal_iUnion_fintype_le _
    _ = (K:ℝ)*p μ m b := by simp [hPPP.stationary,p]
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (p_nonneg μ m b)
lemma anchor_pack (hPPP : PPPBasic μ) (s ell : ℝ) (m K : ℕ) (z : Fin K→Point d)
    (hB : ∀ j,closedBall (z j) (ell/2)⊆Cube d s)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (z i) (ell/2)) (closedBall (z j) (ell/2)))) :
    μ.real (CEvent d s m ell)ᶜ ≤ Real.exp (-(K:ℝ)*μ.real (AEvent (d:=d) 0 m ell)) := by
  let E := fun j : Fin K => AEvent (z j) m ell
  let B := fun j : Fin K => closedBall (z j) (ell/2)
  have he (j) : (restrictC (B j)) ⁻¹' (E j)ᶜ = (E j)ᶜ := by
    rw [Set.preimage_compl,anchor_restrict]
  have hsub : (CEvent d s m ell)ᶜ ⊆ ⋂ j, (E j)ᶜ := by
    intro S hS
    apply Set.mem_iInter.mpr
    intro j hj
    apply hS
    have hl := (anchor_local (S:=S) (z:=z j) (m:=m) (ell:=ell)).1 hj
    exact cycle_mono (anchor_cycle hl) (inter_subset_inter_right _ (hB j)) le_rfl
  calc
    _ ≤ μ.real (⋂ j, (E j)ᶜ) := measureReal_mono hsub
    _ = ∏ j, μ.real ((E j)ᶜ) := by
      have H := hPPP.indep K B (fun j => (E j)ᶜ) (fun _ => isClosed_closedBall.measurableSet)
        hdis (fun j => (hPPP.anchor_meas (z j) m ell).compl)
      simpa only [he] using H
    _ = (1-μ.real (AEvent (d:=d) 0 m ell))^K := by
      simp only [E,probReal_compl_eq_one_sub (hPPP.anchor_meas _ _ _),hPPP.stationary,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := by
      have hP : μ.real (AEvent (d:=d) 0 m ell)≤1 := measureReal_le_one
      calc
        _ ≤ Real.exp (-μ.real (AEvent (d:=d) 0 m ell))^K := by
          apply pow_le_pow_left₀ (sub_nonneg.mpr hP)
          simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-μ.real (AEvent (d:=d) 0 m ell))
        _ = _ := by rw [←Real.exp_nat_mul]; congr 1 <;> ring
lemma lower_grid (hPPP : PPPBasic μ) {s a : ℝ} {m : ℕ} (ha : 0<a) (hm : 0<m)
    (hs : 2*a*m≤s) :
    1-tourP μ s m a ≤ Real.exp (-((1/(3*a))^d*s^d/(m:ℝ)^d*p μ m a)) := by
  let r := a*(m:ℝ)/2
  have hr : 0<r := div_pos (mul_pos ha (Nat.cast_pos.mpr hm)) (by norm_num)
  have h4 : 4*r≤s := by dsimp [r]; linarith
  obtain ⟨K,z,hK,hB,hdis⟩ := pack_grid d hr h4
  have H := anchor_pack μ hPPP s (a*m) m K z hB hdis
  have hK' : (1/(3*a))^d*s^d/(m:ℝ)^d ≤ (K:ℝ) := by
    apply le_trans _ hK
    apply le_of_eq
    rw [←mul_pow,←div_pow]
    congr 1
    dsimp [r]
    field_simp [ha.ne',Nat.cast_ne_zero.mpr hm.ne']
    <;> ring
  rw [probReal_compl_eq_one_sub (hPPP.cycle_meas s m (a*m))] at H
  apply H.trans
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hK' (p_nonneg μ m a)
  unfold tourP p at *
  linarith
end
end AK
