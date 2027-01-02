import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace NearIso
open Set Filter Topology
abbrev P := ℝ × ℝ
noncomputable def h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
noncomputable def row (n : ℕ) : Set P := Set.range (fun k : Fin (n+2) => ((k:ℕ)/((n:ℝ)+1), h n))
def J : Set P := Icc (0:ℝ) 1 ×ˢ ({0} : Set ℝ)
noncomputable def D : Set P := ⋃ n, row n
noncomputable def Xset : Set P := J ∪ D
abbrev X := ↥Xset
lemma h_pos n : 0 < h n := by unfold h; positivity
lemma h_le n : h n ≤ 1 := by unfold h; rw [div_le_iff₀ (by positivity)]; linarith
lemma h_anti : StrictAnti h := by
  intro i j hij
  unfold h
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (Nat.succ_lt_succ hij)
lemma h_lim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma row_finite n : (row n).Finite := finite_range _
lemma row_bounds {n} {x : P} (hx : x ∈ row n) :
    x.1 ∈ Icc (0:ℝ) 1 ∧ x.2 = h n := by
  obtain ⟨k,rfl⟩ := hx
  refine ⟨⟨by positivity,?_⟩,rfl⟩
  rw [div_le_iff₀ (by positivity)]
  have H : (k:ℕ) ≤ n+1 := by omega
  simpa only [one_mul] using (show (k:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast H)
lemma bounds {x : P} (hx : x ∈ Xset) : x.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1 := by
  rcases hx with hx|hx
  · rcases hx with ⟨hx,hy⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨hx,by norm_num⟩
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨a,b⟩ := row_bounds hn
    rw [b]
    exact ⟨a,⟨(h_pos n).le,h_le n⟩⟩
lemma memJ_iff (x : X) : x.val ∈ J ↔ x.val.2 = 0 := by
  constructor
  · exact fun H => H.2
  · intro H
    exact ⟨(bounds x.property).1,H⟩
lemma memD_iff (x : X) : x.val ∈ D ↔ 0 < x.val.2 := by
  constructor
  · intro H
    obtain ⟨n,hn⟩ := mem_iUnion.mp H
    rw [(row_bounds hn).2]
    exact h_pos n
  · intro H
    rcases x.property with hJ|hD
    · have E : x.val.2=0 := hJ.2
      linarith
    · exact hD
lemma high_finite (c : ℝ) (hc : 0 < c) : {x : P | x ∈ Xset ∧ c < x.2}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h_lim.eventually (gt_mem_nhds hc))
  apply ((finite_Iio N).biUnion (t:=row) (fun n _ => row_finite n)).subset
  rintro x ⟨hx,hy⟩
  rcases hx with hJ | hD
  · have E : x.2 = 0 := hJ.2
    linarith
  obtain ⟨n,hn⟩ := mem_iUnion.mp hD
  refine mem_iUnion₂.mpr ⟨n,?_,hn⟩
  by_contra H
  have E := hN n (not_lt.mp H)
  rw [(row_bounds hn).2] at hy
  linarith
lemma X_closed : IsClosed Xset := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hk : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have sub : Xset ⊆ K := fun _ h => bounds h
  rw [← closure_eq_iff_isClosed]
  apply subset_antisymm ?_ subset_closure
  intro x hx
  have b : x ∈ K := closure_minimal sub hk hx
  by_cases e : x.2 = 0
  · exact Or.inl ⟨b.1,e⟩
  · have hp : 0 < x.2 := lt_of_le_of_ne b.2.1 (Ne.symm e)
    let A := {y : P | y ∈ Xset ∧ x.2/2 < y.2}
    have f : A.Finite := high_finite _ (by positivity)
    have H : x ∈ closure A := by
      apply mem_closure_iff_nhds.mpr
      intro U hu
      have v : {y : P | x.2/2 < y.2} ∈ 𝓝 x :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds (by linarith : x.2/2 < x.2))
      obtain ⟨y,hy,hX⟩ := mem_closure_iff_nhds.mp hx (U ∩ {y : P | x.2/2 < y.2}) (inter_mem hu v)
      exact ⟨y,hy.1,hX,hy.2⟩
    rw [f.isClosed.closure_eq] at H
    exact H.1
lemma X_compact : IsCompact Xset :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset X_closed (fun _ hx => bounds hx)
instance : CompactSpace X := isCompact_iff_compactSpace.mp X_compact
lemma isolated_of_pos (x : X) (hx : 0 < x.val.2) : IsOpen ({x} : Set X) := by
  let A := {y : P | y ∈ Xset ∧ x.val.2/2 < y.2}
  let U := {y : X | x.val.2/2 < y.val.2}
  have f : (A \ {x.val}).Finite := (high_finite _ (by positivity)).diff
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hc : IsClosed (Subtype.val ⁻¹' (A \ {x.val}) : Set X) :=
    f.isClosed.preimage continuous_subtype_val
  have E : ({x} : Set X) = U ∩ (Subtype.val ⁻¹' (A \ {x.val}))ᶜ := by
    ext y
    constructor
    · intro hy
      have EY : y=x := hy
      subst y
      simp [U,show x.val.2/2 < x.val.2 by linarith,A]
    · rintro ⟨hy,hnot⟩
      by_contra H
      exact hnot ⟨⟨y.property,hy⟩,fun e => H (Subtype.ext e)⟩
  rw [E]
  exact ho.inter hc.isOpen_compl
noncomputable def base (t : Icc (0:ℝ) 1) : X := ⟨(t.val,0),Or.inl ⟨t.property,rfl⟩⟩
noncomputable def z (n : ℕ) : X := ⟨(0,h n),Or.inr (mem_iUnion.mpr ⟨n,⟨0,by simp [row]⟩⟩)⟩
lemma z_pos n : 0 < (z n).val.2 := h_pos n
lemma z_iso n : IsOpen ({z n} : Set X) := isolated_of_pos _ (z_pos n)
lemma z_inj : Function.Injective z := by
  intro i j e
  apply h_anti.injective
  exact congrArg (fun x : X=>x.val.2) e
lemma base_cont : Continuous base := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk continuous_const
lemma z_lim : Tendsto z atTop (𝓝 (base ⟨0,by norm_num⟩)) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_const_nhds.prodMk_nhds h_lim
end NearIso
