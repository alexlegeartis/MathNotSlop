import Blocks
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Set Filter Topology
namespace HB

structure BadSeq (k l : ℕ) where
  U : ℕ→ℕ
  V : ℕ→ℕ
  good : ∀ i,Good k l (U i) (V i)
  large : Tendsto (fun i=>L (P k l (U i) (V i))) atTop atTop
  small : ∀ η : ℝ, 0<η → ∀ᶠ i in atTop,
    L (rad (P k l (U i) (V i))) ≤ (1/3+η)*L (P k l (U i) (V i))

theorem bad_of_not_growth {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (h : ¬Growth k l) :
    Nonempty (BadSeq k l) := by
  classical
  unfold Growth at h
  push_neg at h
  have hex (i : ℕ) : ∃ U V : ℕ, Good k l U V ∧ i+2≤P k l U V ∧
      L (rad (P k l U V))≤(1/3+1/((i:ℝ)+1))*L (P k l U V) :=
    h (1/((i:ℝ)+1)) (by positivity) (i+2)
  choose U V hgood hlarge hsmall using hex
  refine ⟨⟨U,V,hgood,?_,?_⟩⟩
  · have hh : Tendsto (fun i : ℕ => (P k l (U i) (V i):ℝ)) atTop atTop := by
      apply tendsto_atTop_mono' atTop (f₁ := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
      exact Eventually.of_forall (fun i => by change (i:ℝ)≤(P k l (U i) (V i):ℝ); exact_mod_cast (show i≤P k l (U i) (V i) by linarith [hlarge i]))
    exact Real.tendsto_log_atTop.comp hh
  · intro η hη
    have hlim : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
    have hev : ∀ᶠ i : ℕ in atTop, 1/((i:ℝ)+1)<η := hlim.eventually (gt_mem_nhds hη)
    filter_upwards [hev] with i hi
    have hP := L_pos (P_gt_one hk (hgood i))
    exact (hsmall i).trans (mul_le_mul_of_nonneg_right (by linarith) hP.le)

theorem growth_of_no_bad {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (h : IsEmpty (BadSeq k l)) :
    Growth k l := by
  by_contra hn
  obtain ⟨q⟩ := bad_of_not_growth hk hl hn
  exact h.false q

def bad_subseq {k l : ℕ} (s : BadSeq k l) (f : ℕ→ℕ) (hf : Tendsto f atTop atTop) :
    BadSeq k l where
  U := s.U ∘ f
  V := s.V ∘ f
  good i := s.good (f i)
  large := s.large.comp hf
  small η hη := hf.eventually (s.small η hη)
end HB
