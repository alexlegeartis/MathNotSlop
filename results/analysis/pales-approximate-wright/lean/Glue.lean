import Local
import Spread
import Mathlib.Topology.MetricSpace.Pseudo.Defs
namespace Pales
open Set
theorem left_of {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ a ∈ I, a < x := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hI x hx
  refine ⟨x-r/2,hsub ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
theorem right_of {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ b ∈ I, x < b := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hI x hx
  refine ⟨x+r/2,hsub ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
theorem common_interval {I : Set ℝ} (hI : IsOpen I) (hC : Convex ℝ I)
    {a b c d : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ I ∧
      Icc a b ⊆ Ioo l r ∧ Icc c d ⊆ Ioo l r := by
  have hm : min a c ∈ I := by rcases le_total a c with h|h <;> simp [min_eq_left,min_eq_right,h,ha,hc]
  have hM : max b d ∈ I := by rcases le_total b d with h|h <;> simp [max_eq_left,max_eq_right,h,hb,hd]
  obtain ⟨l,hl,hl'⟩ := left_of hI hm
  obtain ⟨r,hr,hr'⟩ := right_of hI hM
  have hla := hl'.trans_le (min_le_left a c)
  have hlc := hl'.trans_le (min_le_right a c)
  have hbr := (le_max_left b d).trans_lt hr'
  have hdr := (le_max_right b d).trans_lt hr'
  refine ⟨l,r,by linarith,?_,?_,?_⟩
  · intro x hx; exact hC.ordConnected.out hl hr ⟨hx.1.le,hx.2.le⟩
  · intro x hx; exact ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩
  · intro x hx; exact ⟨hlc.trans_le hx.1,hx.2.trans_lt hdr⟩
theorem anchor {I : Set ℝ} (hI : IsOpen I) (hC : Convex ℝ I) (hne : I.Nonempty) :
    ∃ l r c d : ℝ, l<c ∧ c<d ∧ d<r ∧ Ioo l r ⊆ I := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨l,hl,hl'⟩ := left_of hI hx
  obtain ⟨r,hr,hr'⟩ := right_of hI hx
  refine ⟨l,r,(2*l+r)/3,(l+2*r)/3,by linarith,by linarith,by linarith,?_⟩
  intro z hz
  exact hC.ordConnected.out hl hr ⟨hz.1.le,hz.2.le⟩
theorem global_residual (M : MrowiecInput) (N : NgInput)
    {I : Set ℝ} (hI : IsOpen I) (hC : Convex ℝ I) (hne : I.Nonempty)
    {ε δ : ℝ} {f : ℝ → ℝ} (H : Wright I ε δ f) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ∃ A : ℝ →+ ℝ, LocallyBounded I (fun x => f x-A x) ∧
        Wright I ε δ (fun x => f x-A x) := by
  obtain ⟨l₀,r₀,c,d,hlc,hcd,hdr,hsub⟩ := anchor hI hC hne
  have hlr : l₀<r₀ := hlc.trans (hcd.trans hdr)
  have hs₀ : Icc c d ⊆ Ioo l₀ r₀ :=
    fun x hx => ⟨hlc.trans_le hx.1,hx.2.trans_lt hdr⟩
  have hc : c ∈ I := hsub ⟨hlc,hcd.trans hdr⟩
  have hD : d ∈ I := hsub ⟨hlc.trans hcd,hdr⟩
  obtain ⟨A₀,g₀,B₀,hg₀,hB₀⟩ := local_decomp M N H he hd hlr hsub
  obtain ⟨C₀,hC₀⟩ := local_bounded hg₀ hB₀ hs₀
  refine ⟨A₀,?_,H.residual A₀⟩
  intro a ha b hb hab
  obtain ⟨l,r,hlr',hsub',hsab,hscd⟩ := common_interval hI hC ha hb hc hD hab hcd.le
  obtain ⟨A,g,B,hg,hB⟩ := local_decomp M N H he hd hlr' hsub'
  obtain ⟨C₁,hC₁⟩ := local_bounded hg hB hscd
  let D : ℝ →+ ℝ := A-A₀
  have hDcd : ∃ L : ℝ, ∀ x ∈ Icc c d, |D x| ≤ L := by
    refine ⟨C₀+C₁,fun x hx => ?_⟩
    calc
      _ = |(f x-A₀ x)-(f x-A x)| := by congr 1; simp [D]
      _ ≤ |f x-A₀ x|+|f x-A x| := by simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (f x-A₀ x) (-(f x-A x))
      _ ≤ _ := add_le_add (hC₀ x hx) (hC₁ x hx)
  obtain ⟨C₂,hC₂⟩ := spread D c d hcd hDcd a b
  obtain ⟨C₃,hC₃⟩ := local_bounded hg hB hsab
  refine ⟨C₃+C₂,fun x hx => ?_⟩
  change |f x-A₀ x| ≤ _
  calc
    _ = |(f x-A x)+D x| := by congr 1; simp [D]
    _ ≤ |f x-A x|+|D x| := abs_add_le _ _
    _ ≤ _ := add_le_add (hC₃ x hx) (hC₂ x hx)
end Pales
