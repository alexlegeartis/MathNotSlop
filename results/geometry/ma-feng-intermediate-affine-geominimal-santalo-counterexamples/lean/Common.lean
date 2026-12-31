import Endpoints
import Gram
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators

theorem h_eq_supp {d : ℕ} (e : ℝ) : h (f (d:=d)) e=supp e := by funext u; exact h_supp e u
theorem W_eq {d : ℕ} (μ : Measure (sphere d)) (k : ℕ) (e : ℝ) :
    W μ (d+1) k f g e=Wfun μ (supp e) (F (d+1) k f g e) := by
  unfold W Wfun; rw [←h_eq_supp]; rfl
theorem Dual_eq {d : ℕ} (μ : Measure (sphere d)) (m : ℝ) (e : ℝ) :
    Dual μ m f e=dualfun μ m (supp e) := by unfold Dual dualfun; rw [h_eq_supp]
theorem O_eq {d : ℕ} (μ : Measure (sphere d)) (k : ℕ) (p e : ℝ) :
    O μ (d+1) k f g p e=Ofun μ (m k) p (supp e) (F (d+1) k f g e) := by
  unfold O Ofun m; rw [h_eq_supp]

-- All positive-index conjecture conclusions with the exact exception.
def Violations {d : ℕ} (μ : Measure (sphere d)) (H D : sphere d→ℝ) (k : ℕ) : Prop :=
  PosBound D ∧ 1<Wfun μ H D*dualfun μ (m k) H ∧
  ∀ p : ℝ, 1≤p →
    (k=0 ∧ p=1 → Ofun μ (m k) p H D=1 ∧ Gfun μ (m k) p H D=1) ∧
    (¬ (k=0 ∧ p=1) →
      (Wfun μ H D)^(m k-p)<(Ofun μ (m k) p H D)^(m k+p) ∧
      (Wfun μ H D)^(m k-p)<(Gfun μ (m k) p H D)^(m k))

theorem endpoint_violations (reg : SupportRegularity) (comp : SourceComparison)
    {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]
    (sp : SphericalProbability d μ) {e : ℝ} (he : 0<e) (he' : |e|<1/3) :
    Violations μ (supp e) (F (d+1) 0 f g e) 0 := by
  rw [F_zero]
  let H:=supp (d:=d) e
  have hH:=supp_pos (d:=d) he'
  have hD : PosBound (fun _ : sphere d=>1) := ⟨measurable_const,1,1,by norm_num,fun _=>by simp⟩
  have had:=supp_admissible (d:=d) he'
  have hnc : ¬ H=ᵐ[μ] fun _=>E μ H := supp_ae_nonconst sp he.ne' _
  have hh:=endpoint_dual (μ:=μ) hH
  have hm0 : m 0=1 := by norm_num [m]
  refine ⟨hD,?_,?_⟩
  · rw [hm0]
    exact lt_of_le_of_ne hh.1 (fun h => hnc (hh.2.1 h.symm))
  · intro p hp
    rw [hm0]
    constructor
    · intro h
      rw [h.2]
      exact ⟨Ofun_one_one μ,endpoint_geominimal reg H⟩
    · intro hn
      have hp1 : 1<p := lt_of_le_of_ne hp (fun he => hn ⟨rfl,he.symm⟩)
      have hh:=endpoint_affine (μ:=μ) hH hp1
      have hA:=lt_of_le_of_ne hh.1 (fun h=>hnc (hh.2.1 h))
      exact ⟨hA,Gviolated comp sp had hH hD (by norm_num) hp hA⟩

theorem one_index_small (tr : TaylorRpow) (reg : SupportRegularity) (comp : SourceComparison)
    {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]
    (sp : SphericalProbability d μ) (mon : AffineMonotonicity (μ:=μ))
    {k : ℕ} (hk : k<d+1) :
    ∃ δ>0, ∀ e, 0<e → e<δ → Violations μ (supp e) (F (d+1) k f g e) k := by
  by_cases hk0 : k=0
  · subst k
    exact ⟨1/3,by norm_num,fun e he hs=>endpoint_violations reg comp sp he (by rwa [abs_of_pos he])⟩
  · have hd:=actual_moments sp
    have hN : 2≤d+1 := by omega
    obtain ⟨δs,hδs,hs⟩:=santalo_small tr hd hN (by omega : 1≤k) hk
    obtain ⟨δa,hδa,ha⟩:=affine_small tr hd hN (by omega : 1≤k) hk 1 (by norm_num)
    obtain ⟨δf,hδf,hf⟩:=F_pos_small tr hd (N:=d+1) (k:=k) (by omega)
    refine ⟨min (1/3) (min δs (min δa δf)),lt_min (by norm_num) (lt_min hδs (lt_min hδa hδf)),?_⟩
    intro e he hes
    have hb := lt_min_iff.mp hes
    have hb' := lt_min_iff.mp hb.2
    have hb'' := lt_min_iff.mp hb'.2
    have hes' : |e|<1/3 := by rw [abs_of_pos he]; exact hb.1
    have hH:=supp_pos (d:=d) hes'
    have hD:=hf e he hb''.2
    have hs' := hs e he hb'.1
    rw [W_eq,Dual_eq] at hs'
    have h1:=ha e he hb''.1
    rw [W_eq,O_eq] at h1
    have hAll := all_p_from_one mon hH hD (m:=m k) (by unfold m; positivity) h1
    refine ⟨hD,hs',fun p hp=>⟨fun h=>False.elim (hk0 h.1),fun _=>?_⟩⟩
    exact ⟨hAll p hp,Gviolated comp sp (supp_admissible hes') hH hD (by unfold m; positivity) hp (hAll p hp)⟩

theorem finite_common_small (P : ℕ→ℝ→Prop) (n : ℕ)
    (h : ∀ k<n, ∃δ>0,∀ e,0<e→e<δ→P k e) :
    ∃ δ>0,∀ e,0<e→e<δ→∀ k<n,P k e := by
  induction n with
  | zero => exact ⟨1,by norm_num,fun _ _ _ k hk=>False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨a,ha,hr⟩:=ih (fun k hk=>h k (by omega))
    obtain ⟨b,hb,hs⟩:=h n (by omega)
    refine ⟨min a b,lt_min ha hb,fun e he hes k hk=>?_⟩
    by_cases hkn : k=n
    · subst k; exact hs e he (lt_min_iff.mp hes).2
    · exact hr e he (lt_min_iff.mp hes).1 k (by omega)

-- Explicit support-determinant bridge for every positive index including d=0.
theorem all_curvature_indices (sy : SylvesterRankTwo) {d : ℕ} (e : ℝ)
    (k : ℕ) (hk : k<d+1) (u : sphere d) (t : TangentFrame u) :
    (HessianDet t e).coeff k/((d+1).choose k:ℝ)=F (d+1) k f g e u := by
  by_cases hd : 1≤d
  · exact mixed_rank sy hd t k (by omega) e
  · have h0 : k=0 := by omega
    subst k
    rw [mixed_zero,F_zero]
    simp

theorem uniform_violations (tr : TaylorRpow) (reg : SupportRegularity) (comp : SourceComparison)
    (sy : SylvesterRankTwo) {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ]
    (sp : SphericalProbability d μ) (mon : AffineMonotonicity (μ:=μ)) :
    ∃ δ>0, ∀ e,0<e→e<δ →
      (ConvexBody (K d e) ∧ IsSupportOf (K d e) (supp e) ∧
       (∀x∈K d e, -x∈K d e) ∧
       (∀ (u : sphere d) w,0<norm2 w→0<tensorQuad e u w) ∧
       (∀ k<d+1, Violations μ (supp e) (F (d+1) k f g e) k ∧
          ∀ (u : sphere d) (t : TangentFrame u), (HessianDet t e).coeff k/((d+1).choose k:ℝ)=F (d+1) k f g e u)) := by
  obtain ⟨δ,hδ,hr⟩:=finite_common_small (fun k e=>Violations μ (supp e) (F (d+1) k f g e) k) (d+1)
    (fun k hk=>one_index_small tr reg comp sp mon hk)
  refine ⟨min δ (1/3),lt_min hδ (by norm_num),?_⟩
  intro e he hes
  have hb : |e|<1/3 := by rw [abs_of_pos he]; exact (lt_min_iff.mp hes).2
  exact ⟨K_body hb,IsSupport hb,fun x hx=>K_symm hx,fun u w hw=>tensor_pos hb u hw,
    fun k hk=>⟨hr e he (lt_min_iff.mp hes).1 k hk,fun u t=>all_curvature_indices sy e k hk u t⟩⟩

#print axioms MF.endpoint_violations
#print axioms MF.one_index_small
#print axioms MF.uniform_violations
