import Model
open Filter Topology
namespace Dales
noncomputable section
open scoped Classical
variable {Γ : Type*} [AddCommGroup Γ] {B : Type*}
  [NormedCommRing B] [NormedAlgebra ℂ B]

def diffs (s : Finset Γ) := (s.product s).image (fun p => p.2-p.1)
def overlap (s : Finset Γ) (γ : Γ) : ℝ :=
  ((s.filter (fun x => x+γ ∈ s)).card : ℝ) / s.card

lemma overlap_zero (s : Finset Γ) (γ : Γ) (h : γ ∉ diffs s) : overlap s γ = 0 := by
  have he : s.filter (fun x => x+γ ∈ s) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    exact h (Finset.mem_image.mpr ⟨(x,x+γ), Finset.mem_product.mpr ⟨ha,hb⟩,
      by change x+γ-x=γ; abel⟩)
  simp [overlap,he]

def window_of (D : Data Γ B) (F : ℕ → Finset Γ) (hF : ∀ n, (F n).Nonempty)
    (hlim : ∀ γ, Tendsto (fun n => overlap (F n) γ) atTop (𝓝 1))
    (hNorm : ∀ s : Finset Γ, s.Nonempty →
      ‖synth D (diffs s) (fun γ => ((s.filter (fun x => x+γ ∈ s)).card : ℂ)/s.card)‖ ≤ 1) :
    Windows D := by
  let w := fun n => synth D (diffs (F n)) (fun γ => (overlap (F n) γ : ℂ))
  have ev (n : ℕ) (γ : Γ) : D.ev (w n) γ = (overlap (F n) γ : ℂ) := by
    unfold w
    rw [synth_ev]
    split
    · rfl
    · rename_i h; rw [overlap_zero _ _ h, Complex.ofReal_zero]
  refine ⟨w, fun n => (diffs (F n)).filter (fun γ => D.ev (w n) γ ≠ 0),
    ?_, ?_, fun n => synth_mem D _ _, ?_, ?_⟩
  · intro n γ
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hn => ⟨?_,hn⟩⟩
    by_contra h
    exact hn (by rw [ev, overlap_zero _ _ h, Complex.ofReal_zero])
  · intro n γ
    exact ⟨overlap (F n) γ, by unfold overlap; positivity, ev n γ⟩
  · intro n
    simpa only [w,overlap,Complex.ofReal_div,Complex.ofReal_natCast] using hNorm (F n) (hF n)
  · intro γ
    simp_rw [ev]
    simpa only [Complex.ofReal_one,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (hlim γ)
end
end Dales
