import Base
import Periods
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Metrizable.Urysohn
open Set Function Topology TopologicalSpace Filter
namespace FGP
noncomputable section
variable (C : Type*) [TopologicalSpace C] (r : ℕ) [NeZero r]
lemma perfect_prod_left [PerfectSpace C] : PerfectSpace (C × ZMod r) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  rintro ⟨x,j⟩
  have h : Tendsto (fun y : C => (y,j)) (𝓝[≠] x) (𝓝[≠] (x,j)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(?_ : Tendsto _ (𝓝 x) _).mono_left nhdsWithin_le_nhds,?_⟩
    · exact (continuous_id.prodMk continuous_const).continuousAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun he => hy (congrArg Prod.fst he)
  exact h.neBot
def cycleRot : C × ZMod r ≃ₜ C × ZMod r where
  toFun p := (p.1,p.2+1)
  invFun p := (p.1,p.2-1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := continuous_fst.prodMk ((continuous_of_discreteTopology
    (f := fun j : ZMod r => j+1)).comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_of_discreteTopology
    (f := fun j : ZMod r => j-1)).comp continuous_snd)
lemma cycleRot_periods [Nonempty C] [CompactSpace C] :
    PeriodSet (cycleRot C r) = {d | 0 < d ∧ d ∣ r} := by
  ext d
  constructor
  · rintro ⟨hd,L,_,_,e⟩
    refine ⟨hd,?_⟩
    rw [← e]
    apply IsPeriodicPt.minimalPeriod_dvd
    change (fun A : Set (C × ZMod r) => cycleRot C r '' A)^[r] L = L
    rw [image_iter]
    have it (n : ℕ) (p : C × ZMod r) : (⇑(cycleRot C r))^[n] p = (p.1,p.2+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',ih]
        change (p.1,p.2+n+1) = _
        rw [Nat.cast_succ,add_assoc]
    have ident : (⇑(cycleRot C r))^[r] = id := by
      funext p; rw [it]; simp
    rw [ident,image_id]
  · rintro ⟨hd,dr⟩
    let T := fun j : ZMod r => range (fun x : C => (x,j))
    refine cycle_divisors T (fun j => isCompact_range (continuous_id.prodMk continuous_const)) ?_ ?_ hd dr
    · intro j
      unfold T
      rw [← range_comp]
      rfl
    · intro j
      obtain ⟨x⟩ := ‹Nonempty C›
      refine ⟨(x,j),⟨x,rfl⟩,?_⟩
      rintro i ⟨y,e⟩
      exact congrArg Prod.snd e
lemma cycleRot_cantor [Nonempty C] [CompactSpace C] [MetrizableSpace C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] : Cantor (C × ZMod r) :=
  ⟨inferInstance,inferInstance,inferInstance,loc_compact_Haus_tot_disc_of_zero_dim,
    perfect_prod_left C r⟩
end
end FGP
