import Companions
open Set Filter Topology
namespace GammaRatio
noncomputable section

-- VI-2212 contributed the specialization to the normalized exponent.
theorem normalized_gap (p : LogGammaPrior) (lp : LaplaceTheory) (ct : ClassesTheory)
    (gp : GammaTheory) (cv : KernelLogConvex) {h : ℝ} (hh : 0 < h) :
    (BF (G h) ↔ 1 ≤ h) ∧
    (CBF (G h) ↔ ∃ n : ℕ, 0<n ∧ h = (n : ℝ)) := by
  obtain ⟨hb,hc⟩ := exact_classification p lp ct gp cv hh (one_div_pos.mpr hh)
  have he : h≤(⌈h⌉₊:ℝ) := Nat.le_ceil h
  have hp := hh.trans_le he
  unfold G
  rw [hb,hc,le_min_iff,and_iff_left le_rfl,div_le_iff₀ hh,one_mul,div_le_div_iff₀ hh hp,one_mul,one_mul]
  refine ⟨Iff.rfl,⟨fun hle=>⟨⌈h⌉₊,ceil_pos hh,le_antisymm he hle⟩,?_⟩⟩
  rintro ⟨n,hn,rfl⟩
  simp

/-- The actual source formula, including the diagonal as in QA (2.1). -/
def W (s t x:ℝ) : ℝ := if s=t then Real.exp (psi (x+s))
  else (Real.Gamma (x+s)/Real.Gamma (x+t))^(1/(s-t))
def Wnorm (s t x:ℝ) : ℝ := W s t (x-min s t)

def omegaST (s t x:ℝ) : ℝ := (psi (x+s)-psi (x+t))/(s-t)
def Pnorm (s t x:ℝ) : ℝ := Wnorm s t x*omegaST s t (x-min s t)
def Qnorm (s t x:ℝ) : ℝ := 1/(omegaST s t (x-min s t))-Wnorm s t x

lemma Wnorm_diagonal (s x:ℝ) : Wnorm s s x=diagonal x := by simp [Wnorm,W,diagonal,sub_add_cancel]
lemma Wnorm_gap {s t x:ℝ} (hst:s≠t) (hx:0<x) : Wnorm s t x=G |s-t| x := by
  have hh : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  rcases lt_or_gt_of_ne hst with hl|hg
  · unfold Wnorm W
    rw [if_neg hst,min_eq_left hl.le,abs_of_neg (sub_neg.mpr hl)]
    have he : -(s-t)=t-s := by ring
    rw [he,sub_add_cancel,show x-s+t=x+(t-s) by ring]
    unfold G R ratio
    rw [show 1/(s-t)= -(1/(t-s)) by congr 1 <;> field_simp <;> ring]
    have h₁ := Real.Gamma_pos_of_pos hx
    have h₂ := Real.Gamma_pos_of_pos (show 0<x+(t-s) by linarith)
    have hi : Real.Gamma x/Real.Gamma (x+(t-s))=(Real.Gamma (x+(t-s))/Real.Gamma x)⁻¹ := by field_simp
    rw [hi,Real.rpow_neg (by positivity),Real.inv_rpow (by positivity),inv_inv]
  · unfold Wnorm W G R ratio
    rw [if_neg hst,min_eq_right hg.le,abs_of_pos (sub_pos.mpr hg),show x-t+s=x+(s-t) by ring,sub_add_cancel]
lemma omegaST_gap {s t x:ℝ} (hst:s≠t) : omegaST s t (x-min s t)=omega |s-t| x := by
  unfold omegaST omega
  rcases lt_or_gt_of_ne hst with hl|hg
  · rw [min_eq_left hl.le,abs_of_neg (sub_neg.mpr hl),show -(s-t)=t-s by ring,sub_add_cancel,show x-s+t=x+(t-s) by ring]
    field_simp [hst,sub_ne_zero.mpr hst.symm]
    ring
  · rw [min_eq_right hg.le,abs_of_pos (sub_pos.mpr hg),show x-t+s=x+(s-t) by ring,sub_add_cancel]
lemma Pnorm_gap (gp:GammaTheory) {s t x:ℝ} (hst:s≠t) (hx:0<x) : Pnorm s t x=P |s-t| x := by
  rw [Pnorm,Wnorm_gap hst hx,omegaST_gap hst,P_formula gp (abs_pos.mpr (sub_ne_zero.mpr hst)) hx]
lemma Qnorm_gap {s t x:ℝ} (hst:s≠t) (hx:0<x) : Qnorm s t x=Q |s-t| x := by
  rw [Qnorm,Wnorm_gap hst hx,omegaST_gap hst,Q]

/-- Exact answer to the unqualified original question (nonzero and diagonal gaps),
with the domain translated by min(s,t). -/
theorem source_W_exact (p:LogGammaPrior) (lp:LaplaceTheory) (ct:ClassesTheory)
    (gp:GammaTheory) (cv:KernelLogConvex) (s t:ℝ) :
    (BF (Wnorm s t) ↔ 1≤|s-t|) ∧
    (CBF (Wnorm s t) ↔ ∃ n:ℕ,0<n ∧ |s-t|=(n:ℝ)) := by
  by_cases he:s=t
  · subst t
    constructor
    · constructor
      · intro hf
        exact False.elim (diagonal_not_bernstein ct gp (bf_congr hf (fun x hx=>(Wnorm_diagonal s x).symm)))
      · intro hl; norm_num at hl
    · constructor
      · intro hf
        exact False.elim (diagonal_not_bernstein ct gp (bf_congr (ct.cbf_bf _ hf) (fun x hx=>(Wnorm_diagonal s x).symm)))
      · rintro ⟨n,hn,he⟩
        simp at he
        have hn0 : n=0 := by exact_mod_cast he.symm
        omega
  · obtain ⟨hb,hc⟩ := normalized_gap p lp ct gp cv (abs_pos.mpr (sub_ne_zero.mpr he))
    constructor
    · constructor
      · intro hf; exact hb.1 (bf_congr hf (fun x hx=>(Wnorm_gap he hx).symm))
      · intro hf; exact bf_congr (hb.2 hf) (fun x hx=>Wnorm_gap he hx)
    · constructor
      · intro hf; exact hc.1 (cbf_congr hf (fun x hx=>(Wnorm_gap he hx).symm))
      · intro hf; exact cbf_congr (hc.2 hf) (fun x hx=>Wnorm_gap he hx)

theorem source_PQ_exact (p:LogGammaPrior) (lp:LaplaceTheory) (ct:ClassesTheory)
    (gp:GammaTheory) (cv:KernelLogConvex) {s t:ℝ} (hst:s≠t) :
    (CM (Pnorm s t) ↔ 1≤|s-t|) ∧ (CM (Qnorm s t) ↔ |s-t|=1) := by
  have hh : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  constructor
  · rw [←P_cm_iff p lp ct gp cv hh]
    exact ⟨fun h=>cm_congr h (fun x hx=>(Pnorm_gap gp hst hx).symm),fun h=>cm_congr h (fun x hx=>Pnorm_gap gp hst hx)⟩
  · rw [←Q_cm_iff gp hh]
    exact ⟨fun h=>cm_congr h (fun x hx=>(Qnorm_gap hst hx).symm),fun h=>cm_congr h (fun x hx=>Qnorm_gap hst hx)⟩

end
end GammaRatio
