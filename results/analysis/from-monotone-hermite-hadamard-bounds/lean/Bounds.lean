import Constants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FromHH
open Set Finset MeasureTheory intervalIntegral

abbrev Jet := ℕ → ℝ → ℝ
abbrev I := Set.Icc (0:ℝ) 1

/-- The actual successive derivatives on the source's closed unit interval. -/
def Smooth (f : Jet) : Prop := ∀ j x, x∈I → HasDerivWithinAt (f j) (f (j+1) x) I x

def NonnegHigh (f : Jet) : Prop := ∀ j≥3, ∀ x∈I, 0≤f j x

def Growth (f : Jet) : Prop := ∀ j≥3, ∀ x∈I, f (j+1) x≤2*f j x

noncomputable def U (f : Jet) (k : ℕ) : ℝ :=
  f 0 (1/2) + (∑ j∈Ico 1 k, d j*f (2*j) (b (j+1))) +
    d k/a k*(f (2*k-1) 1-f (2*k-1) (b k))
noncomputable def L (f : Jet) (k : ℕ) : ℝ :=
  f 0 (1/2) + (∑ j∈Ico 1 k, d j*f (2*j) (mu (j+1))) + d k*f (2*k) 0

def Nested (f : Jet) : Prop := ∀ k≥1, L f k≤L f (k+1) ∧ U f (k+1)≤U f k

theorem lower_step (f : Jet) {k : ℕ} (hk : 1≤k) :
    L f (k+1)-L f k =
      d k*(f (2*k) (mu (k+1))-f (2*k) 0)+d (k+1)*f (2*(k+1)) 0 := by
  simp only [L,Finset.sum_Ico_succ_top hk]
  ring

theorem upper_step (f : Jet) {k : ℕ} (hk : 1≤k) :
    U f k-U f (k+1)=d k*((f (2*k-1) 1-f (2*k-1) (b k))/a k-
      f (2*k) (b (k+1))-r k*(f (2*(k+1)-1) 1-f (2*(k+1)-1) (b (k+1)))/a (k+1)) := by
  simp only [U,Finset.sum_Ico_succ_top hk]
  rw [d_succ]
  ring

theorem smooth_cont (f : Jet) (hf : Smooth f) (j : ℕ) : ContinuousOn (f j) I :=
  fun x hx ↦ (hf j x hx).continuousWithinAt

theorem smooth_derivAt (f : Jet) (hf : Smooth f) (j : ℕ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (f j) (f (j+1) x) x :=
  (hf j x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem interval_sub {u v : ℝ} (hu : 0≤u) (hv : v≤1) : Icc u v⊆I :=
  fun _ hx ↦ ⟨hu.trans hx.1,hx.2.trans hv⟩

theorem jet_int (f : Jet) (hf : Smooth f) (j : ℕ) {u v : ℝ}
    (hu : 0≤u) (huv : u≤v) (hv : v≤1) :
    (∫ t in u..v, f (j+1) t)=f j v-f j u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
  · exact (smooth_cont f hf j).mono (interval_sub hu hv)
  · intro x hx
    exact smooth_derivAt f hf j ⟨lt_of_le_of_lt hu hx.1,lt_of_lt_of_le hx.2 hv⟩
  · exact ((smooth_cont f hf (j+1)).mono (interval_sub hu hv)).intervalIntegrable_of_Icc huv

theorem jet_mono (f : Jet) (hf : Smooth f) (j : ℕ) (h : ∀ x∈I,0≤f (j+1) x) :
    MonotoneOn (f j) I := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (smooth_cont f hf j)
  · intro x hx
    exact (hf j x (interior_subset hx)).mono interior_subset
  · intro x hx; exact h x (interior_subset hx)

theorem integral_diff (f : Jet) (hf : Smooth f) {k : ℕ} (hk : 1≤k) :
    U f k-U f (k+1)=d k*((∫ t in b k..1, f (2*k) t)/a k-
      f (2*k) (b (k+1))-r k*(∫ t in b (k+1)..1, f (2*(k+1)) t)/a (k+1)) := by
  rw [upper_step f hk]
  have h1 := jet_int f hf (2*k-1) (b_mem k).1 (b_mem k).2 le_rfl
  have h2 := jet_int f hf (2*(k+1)-1) (b_mem (k+1)).1 (b_mem (k+1)).2 le_rfl
  have e1 : 2*k-1+1=2*k := by omega
  have e2 : 2*(k+1)-1+1=2*(k+1) := by omega
  rw [e1] at h1; rw [e2] at h2
  rw [h1,h2]

theorem lower_nested (f : Jet) (hf : Smooth f) (hn : NonnegHigh f) {k : ℕ} (hk : 1≤k) :
    L f k≤L f (k+1) := by
  have hm := jet_mono f hf (2*k) (hn _ (by omega))
  have h := hm (show (0:ℝ)∈I from ⟨le_rfl,by norm_num⟩) (mu_mem k) (mu_mem k).1
  have hd := mul_nonneg (d_pos k).le (sub_nonneg.mpr h)
  have he := mul_nonneg (d_pos (k+1)).le (hn (2*(k+1)) (by omega) 0 ⟨le_rfl,by norm_num⟩)
  have hs := lower_step f hk
  linarith

end FromHH
