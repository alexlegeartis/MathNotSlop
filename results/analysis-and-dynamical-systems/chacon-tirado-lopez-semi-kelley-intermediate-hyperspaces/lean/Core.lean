import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
namespace Spiral
open Set TopologicalSpace
open scoped Topology
noncomputable section

abbrev Circle := AddCircle (1:ℝ)
abbrev P := ℝ × Circle
abbrev H := NonemptyCompacts P
abbrev H2 := NonemptyCompacts H

def ell : ℝ := 1/12
def eta : ℝ := 1/120
def c : ℝ := 1/(2*Real.pi)
theorem c_pos : 0<c := by unfold c; positivity [Real.pi_pos]
theorem c_lt : c<1/4 := by
  unfold c
  apply (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith [Real.pi_gt_three]

def ang (u : ℝ) : Circle := (u : Circle)
theorem ang_cont : Continuous ang := by
  unfold ang
  fun_prop

theorem ang_dist_le (u v : ℝ) : dist (ang u) (ang v)≤|u-v| := by
  rw [dist_eq_norm]
  change ‖((u:Circle)-(v:Circle))‖≤|u-v|
  rw [← QuotientAddGroup.mk_sub]
  exact by simpa [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (m:=u-v) (S:=AddSubgroup.zmultiples (1:ℝ)))

theorem ang_dist_eq {u v : ℝ} (h : |u-v|≤1/2) : dist (ang u) (ang v)=|u-v| := by
  rw [dist_eq_norm]
  change ‖((u:Circle)-(v:Circle))‖=|u-v|
  rw [← QuotientAddGroup.mk_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1:ℝ)≠0)).mpr (by simpa using h)

theorem ang_add_int (u : ℝ) (n : ℤ) : ang (u+n)=ang u := by
  change ((u+n:ℝ):Circle)=(u:Circle)
  rw [QuotientAddGroup.mk_add]
  simp

theorem ang_add_nat (u : ℝ) (n : ℕ) : ang (u+n)=ang u := by
  exact_mod_cast ang_add_int u (n:ℤ)

/-- Full nonempty compact interval of real line. -/
def unitI : NonemptyCompacts ℝ := ⟨⟨Icc 0 1,isCompact_Icc⟩,⟨0,by norm_num⟩⟩

def segment {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a b : ℝ) :
    NonemptyCompacts Z :=
  unitI.map (fun u => f (a+(b-a)*u)) (hf.comp (by fun_prop))

theorem segment_mem {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f)
    (a b : ℝ) (z : Z) :
    z∈segment f hf a b ↔ ∃ u∈Icc (0:ℝ) 1, f (a+(b-a)*u)=z := by
  rfl

theorem segment_mem_interval {Z : Type*} [TopologicalSpace Z] {f : ℝ→Z} {hf : Continuous f}
    {a b : ℝ} (hab : a≤b) {z : Z} :
    z∈segment f hf a b ↔ ∃ t∈Icc a b, f t=z := by
  rw [segment_mem]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨a+(b-a)*u,⟨by nlinarith [hu.1],by nlinarith [hu.2]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    by_cases h : a=b
    · have h' : t=a := by linarith [ht.1,ht.2]
      exact ⟨0,by norm_num,by simp [h',h]⟩
    · have hb : 0<b-a := by linarith [lt_of_le_of_ne hab h]
      refine ⟨(t-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ht.1) hb.le,
        (div_le_one hb).mpr (by linarith [ht.2])⟩,?_⟩
      congr 1
      field_simp
      ring

theorem segment_rev {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a b : ℝ) :
    segment f hf a b=segment f hf b a := by
  apply NonemptyCompacts.ext
  ext z
  change z∈segment f hf a b ↔ z∈segment f hf b a
  simp only [segment_mem]
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩ <;>
    convert h using 2 <;> ring

theorem segment_start {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a b : ℝ) :
    f a∈segment f hf a b := (segment_mem f hf a b _).mpr ⟨0,by norm_num,by simp⟩
theorem segment_end {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a b : ℝ) :
    f b∈segment f hf a b := (segment_mem f hf a b _).mpr ⟨1,by norm_num,by congr 1; ring⟩
theorem segment_same {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a : ℝ) :
    segment f hf a a={f a} := by
  apply NonemptyCompacts.ext
  ext z
  change z∈segment f hf a a ↔ z∈({f a}:NonemptyCompacts Z)
  rw [segment_mem,NonemptyCompacts.mem_singleton]
  constructor
  · rintro ⟨u,hu,h⟩; simpa using h.symm
  · intro h; exact ⟨0,by norm_num,by simpa using h.symm⟩

theorem segment_connected {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) (a b : ℝ) :
    IsConnected (segment f hf a b : Set Z) := by
  change IsConnected ((fun u : ℝ => f (a+(b-a)*u)) '' Icc 0 1)
  exact (isConnected_Icc (by norm_num)).image _ (hf.comp (by fun_prop)).continuousOn

theorem segment_cont {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (hf : Continuous f) :
    Continuous (fun p : ℝ×ℝ => segment f hf p.1 p.2) := by
  unfold segment
  apply Continuous.nonemptyCompacts_map' continuous_const
  exact hf.comp (by fun_prop)

theorem nc_near {Z : Type*} [MetricSpace Z] {A B : NonemptyCompacts Z}
    {x : Z} (hx : x∈A) {r : ℝ} (hd : dist A B<r) :
    ∃ y∈B, dist x y<r := by
  rw [Metric.NonemptyCompacts.dist_eq] at hd
  exact Metric.exists_dist_lt_of_hausdorffDist_lt hx hd (edist_ne_top A B)

theorem nc_dist_le {Z : Type*} [MetricSpace Z] {A B : NonemptyCompacts Z} {r : ℝ}
    (hr : 0≤r) (H1 : ∀ x∈A, ∃ y∈B, dist x y≤r)
    (H2 : ∀ y∈B, ∃ x∈A, dist y x≤r) : dist A B≤r := by
  rw [Metric.NonemptyCompacts.dist_eq]
  exact Metric.hausdorffDist_le_of_mem_dist hr H1 H2

def angleImage (A : H) : NonemptyCompacts Circle := A.map Prod.snd continuous_snd

theorem angleImage_cont : Continuous angleImage :=
  continuous_snd.nonemptyCompacts_map

theorem angleImage_mem (A : H) (z : Circle) :
    z∈angleImage A ↔ ∃ x∈A, x.2=z := Iff.rfl

def circularArc (a : ℝ) : NonemptyCompacts Circle := segment ang ang_cont a (a+ell)
theorem circularArc_cont : Continuous circularArc :=
  (segment_cont ang ang_cont).comp (show Continuous (fun a : ℝ => (a,a+ell)) by fun_prop)

def family {Z : Type*} [TopologicalSpace Z] (f : ℝ→Z) (a b : ℝ) : Set Z := f '' Icc a b

theorem family_compact {Z : Type*} [TopologicalSpace Z] {f : ℝ→Z} (hf : Continuous f) (a b : ℝ) :
    IsCompact (family f a b) := isCompact_Icc.image hf
theorem family_connected {Z : Type*} [TopologicalSpace Z] {f : ℝ→Z} (hf : Continuous f)
    {a b : ℝ} (h : a≤b) : IsConnected (family f a b) :=
  (isConnected_Icc h).image _ hf.continuousOn

#print axioms nc_dist_le
#print axioms segment_cont
end
end Spiral
