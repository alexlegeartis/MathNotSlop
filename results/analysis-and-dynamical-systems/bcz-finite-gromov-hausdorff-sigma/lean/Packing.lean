import GH
import Operations
import Mathlib.Topology.Compactness.Compact
noncomputable section
open Set Function Finset Filter
open scoped Topology
namespace BCZ

def Packing {α β:Type*} (D:PD α) (r:ℝ) (f:β→α) : Prop :=
  ∀ i j, i ≠ j → r ≤ D.d (f i) (f j)

theorem packing_injective {α β:Type*} {D:PD α} {r:ℝ} {f:β→α} (hr:0<r) (hf:Packing D r f) :
    Injective f := by
  intro i j h
  by_contra hn
  have H := hf i j hn
  rw [h,D.self] at H
  linarith

theorem packing_card_le {α β:Type*} [Fintype α] [Fintype β] {D:PD α}
    {r:ℝ} {f:β→α} (hr:0<r) (hf:Packing D r f) :
    Fintype.card β≤Fintype.card α := Fintype.card_le_of_injective f (packing_injective hr hf)

-- A correspondence transports a packing with loss at most its distortion.
theorem packing_transport {α β γ:Type*} [Nonempty α]
    {D:PD α} {E:PD β} (R:Corr α β) {δ r:ℝ}
    (hR:R.distortion D E≤δ) (f:γ→α) (hf:Packing D r f) :
    ∃ g:γ→β,Packing E (r-δ) g := by
  let g := fun i=>Classical.choose (R.left (f i))
  refine ⟨g,?_⟩
  intro i j hne
  have hi : (f i,g i)∈R.rel := Classical.choose_spec (R.left (f i))
  have hj : (f j,g j)∈R.rel := Classical.choose_spec (R.left (f j))
  have H := Corr.dis_le_iff.mp hR _ _ _ _ hi hj
  linarith [(abs_le.mp H).2,hf i j hne]

theorem near_packing {β:Type*} (x y:GH) {δ r:ℝ} (hd:dist x y≤δ)
    (f:β→Fin (Rep x).n) (hf:Packing (Rep x).D r f) :
    ∃ g:β→Fin (Rep y).n,Packing (Rep y).D (r-2*δ) g := by
  have hd' : dist (mkGH (Rep x)) (mkGH (Rep y))≤δ := by rwa [mkGH_Rep,mkGH_Rep]
  obtain ⟨R,hR⟩ := (mkGH_near_iff _ _ _).mp hd'
  exact packing_transport R hR f hf

theorem near_code_packing {β:Type*} (X Y:Code) {δ r:ℝ}
    (hd:dist (mkGH X) (mkGH Y)≤δ)
    (f:β→Fin X.n) (hf:Packing X.D r f) :
    ∃ g:β→Fin Y.n,Packing Y.D (r-2*δ) g := by
  obtain ⟨R,hR⟩ := (mkGH_near_iff _ _ _).mp hd
  exact packing_transport R hR f hf

-- The bound is uniform on every compact family, not just on a fixed
-- finite-cardinality stratum.
theorem compact_packing_bound (C:Set GH) (hC:IsCompact C) (r:ℝ) (hr:0<r) :
    ∃ N:ℕ,∀ x∈C,∀ k:ℕ,∀ f:Fin k→Fin (Rep x).n,Packing (Rep x).D r f→k≤N := by
  classical
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun y:GH=>Metric.ball y (r/8))
    (fun _=>Metric.isOpen_ball) (by intro x hx; exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by linarith)⟩)
  let N := ∑ y∈s,(Rep y).n
  refine ⟨N,?_⟩
  intro x hx k f hf
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hxy' : dist x y≤r/8 := (Metric.mem_ball.mp hxy).le
  obtain ⟨g,hg⟩ := near_packing x y hxy' f hf
  have H := packing_card_le (show 0<r-2*(r/8) by linarith) hg
  simp only [Fintype.card_fin] at H
  exact H.trans (Finset.single_le_sum (fun y hy=>Nat.zero_le (Rep y).n) hy)

-- Compact-family exclusion by a packing which persists under GH limits.
theorem exclude_by_packing (C:Set GH) (hC:IsCompact C) (r:ℝ) (hr:0<r) :
    ∃ N:ℕ,∀ x∈C,∀ y:GH,dist y x≤r/2→
      ∀ k:ℕ,∀ f:Fin k→Fin (Rep y).n,Packing (Rep y).D (2*r) f→k≤N := by
  obtain ⟨N,hN⟩ := compact_packing_bound C hC r hr
  refine ⟨N,?_⟩
  intro x hx y hxy k f hf
  obtain ⟨g,hg⟩ := near_packing y x hxy f hf
  apply hN x hx k g
  intro i j hn
  linarith [hg i j hn]

-- Relabeling arbitrary finite metrics into the canonical finite array.
theorem fromFinite_packing {α β:Type*} [Fintype α] [Nonempty α] {D:PD α}
    {r:ℝ} (f:β→α) (hf:Packing D r f) :
    ∃ g:β→Fin (Rep (fromFinite D)).n,Packing (Rep (fromFinite D)).D r g := by
  let X := Code.ofFinite D
  let f' := (Code.equivOfFinite D) ∘ f
  have hf' : Packing X.D r f' := by
    intro i j h
    change r≤X.D.d (Code.equivOfFinite D (f i)) (Code.equivOfFinite D (f j))
    rw [Code.ofFinite_d]; exact hf i j h
  have H : dist (mkGH X) (mkGH (Rep (fromFinite D)))≤0 := by
    rw [mkGH_Rep]; change dist (fromFinite D) (fromFinite D)≤0; simp
  obtain ⟨g,hg⟩ := near_code_packing X (Rep (fromFinite D)) H f' hf'
  exact ⟨g,by simpa using hg⟩

end BCZ
