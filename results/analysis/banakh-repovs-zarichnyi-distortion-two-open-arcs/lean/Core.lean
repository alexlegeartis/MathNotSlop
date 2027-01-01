import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped NNReal ENNReal
open Set Metric Filter Topology
namespace BRZ
noncomputable section

/-- The closed-ball form of the de Groot property GP₁. -/
def GP1 (X : Type*) [MetricSpace X] : Prop :=
  ∀ c x y z : X, ∀ r : ℝ,
    dist x c ≤ r → dist y c ≤ r → dist z c ≤ r →
    dist x y ≤ r ∨ dist x z ≤ r ∨ dist y z ≤ r

/-- Exactly the four-point formulation of GP₁ in the original article. -/
def FourPointGP1 (X : Type*) [MetricSpace X] : Prop :=
  ∀ c x y z : X,
    dist x y ≤ max (dist x c) (max (dist y c) (dist z c)) ∨
    dist x z ≤ max (dist x c) (max (dist y c) (dist z c)) ∨
    dist y z ≤ max (dist x c) (max (dist y c) (dist z c))

theorem gp1_iff_fourPoint {X:Type*} [MetricSpace X] : GP1 X ↔ FourPointGP1 X := by
  constructor
  · intro h c x y z
    let r := max (dist x c) (max (dist y c) (dist z c))
    exact h c x y z r (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro h c x y z r hx hy hz
    have H := max_le hx (max_le hy hz)
    rcases h c x y z with hxy|hxz|hyz
    · exact Or.inl (hxy.trans H)
    · exact Or.inr (Or.inl (hxz.trans H))
    · exact Or.inr (Or.inr (hyz.trans H))

/-- Bounds on the open unit interval, expressed without rescaling the metric. -/
structure Control {X:Type*} [MetricSpace X] (f:ℝ→X) where
  L : ℝ≥0
  ell : ℝ
  Lpos : 0<(L:ℝ)
  ellpos : 0<ell
  ratio : (L:ℝ)<2*ell
  lower : ∀ s∈Ioo (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) 1, ell*|s-t|≤dist (f s) (f t)
  upper : ∀ s∈Ioo (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) 1, dist (f s) (f t)≤(L:ℝ)*|s-t|

variable {X:Type*} [MetricSpace X] {f:ℝ→X}

lemma Control.lipschitz (h:Control f) : LipschitzOnWith h.L f (Ioo (0:ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simpa only [Real.dist_eq] using h.upper s hs t ht

lemma Control.continuousOn (h:Control f) : ContinuousOn f (Ioo (0:ℝ) 1) :=
  h.lipschitz.continuousOn

lemma subarc_inside {a b:ℝ} (ha:0<a) (hb:b<1) : Icc a b ⊆ Ioo (0:ℝ) 1 :=
  fun _ ht=>⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩

def arc (f:ℝ→X) (a b:ℝ) : Set X := f '' Icc a b
def radius (f:ℝ→X) (a b:ℝ) (x:X) : ℝ := infDist x (arc f a b)
def good (f:ℝ→X) (a b:ℝ) : Set X :=
  {x | 2*radius f a b x<dist x (f a) ∧ 2*radius f a b x<dist x (f b)}
def nearest (f:ℝ→X) (a b:ℝ) (x:X) : Set ℝ :=
  {t∈Icc a b | dist x (f t)=radius f a b x}

lemma arc_compact (h:Control f) {a b:ℝ} (ha:0<a) (hb:b<1) :
    IsCompact (arc f a b) := isCompact_Icc.image_of_continuousOn (h.continuousOn.mono (subarc_inside ha hb))

lemma arc_nonempty (f:ℝ→X) {a b:ℝ} (hab:a≤b) : (arc f a b).Nonempty :=
  ⟨f a,⟨a,⟨le_rfl,hab⟩,rfl⟩⟩

lemma radius_continuous (f:ℝ→X) (a b:ℝ) : Continuous (radius f a b) :=
  continuous_infDist_pt _

lemma radius_positive (h:Control f) {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<1) {x:X}
    (hx:x∉arc f a b) : 0<radius f a b x :=
  ((arc_compact h ha hb).isClosed.notMem_iff_infDist_pos (arc_nonempty f hab)).mp hx

lemma radius_le {a b:ℝ} {x:X} {t:ℝ} (ht:t∈Icc a b) : radius f a b x≤dist x (f t) :=
  infDist_le_dist_of_mem ⟨t,ht,rfl⟩

lemma radius_zero {a b:ℝ} {x:X} (hx:x∈arc f a b) : radius f a b x=0 :=
  infDist_zero_of_mem hx

lemma radius_lip (f:ℝ→X) (a b:ℝ) (x y:X) :
    radius f a b x≤radius f a b y+dist x y := infDist_le_infDist_add_dist

lemma good_open (f:ℝ→X) (a b:ℝ) : IsOpen (good f a b) :=
  (isOpen_lt (continuous_const.mul (radius_continuous f a b))
    (continuous_id.dist continuous_const)).inter
  (isOpen_lt (continuous_const.mul (radius_continuous f a b))
    (continuous_id.dist continuous_const))

lemma nearest_nonempty (h:Control f) {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<1) (x:X) :
    (nearest f a b x).Nonempty := by
  obtain ⟨y,hy,he⟩ := (arc_compact h ha hb).exists_infDist_eq_dist (arc_nonempty f hab) x
  obtain ⟨t,ht,rfl⟩:=hy
  exact ⟨t,ht,he.symm⟩

lemma nearest_compact (h:Control f) {a b:ℝ} (ha:0<a) (hb:b<1) (x:X) :
    IsCompact (nearest f a b x) := by
  have hc : ContinuousOn (fun t=>dist x (f t)) (Icc a b) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk (h.continuousOn.mono (subarc_inside ha hb)))
  have hk : IsClosed (nearest f a b x) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact isCompact_Icc.of_isClosed_subset hk inter_subset_left

end
end BRZ
