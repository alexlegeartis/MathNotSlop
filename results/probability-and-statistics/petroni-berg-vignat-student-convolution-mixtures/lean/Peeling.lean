import MeasureSupport
noncomputable section
open Filter Topology Set MeasureTheory
namespace StudentMix

def removeAt (μ:Measure ℝ) (L:ℝ):Measure ℝ := μ.restrict ({L}ᶜ)
instance (μ:Measure ℝ) [IsFiniteMeasure μ] (L:ℝ):IsFiniteMeasure (removeAt μ L):=by
  unfold removeAt
  infer_instance

lemma integral_split (K:KernelData) (μ:Measure ℝ) (L:ℝ)
    (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ) (n:ℕ):
    Contribution K μ L n=μ.real {L}*K.k L n+Contribution K (removeAt μ L) L n:=by
  have H:=integral_add_compl (s:={L}) (measurableSet_singleton L) (hi n)
  rw [integral_singleton,smul_eq_mul,K.level_same] at H
  exact H.symm

lemma integrate_next (K:KernelData) (μ:Measure ℝ) (L:ℝ) (n:ℕ):
    Contribution K μ (L-1) n=time n*Contribution K μ L n:=by
  unfold Contribution
  simp_rw [K.level_next]
  rw [integral_const_mul]

lemma next_integrable (K:KernelData) (μ:Measure ℝ) (L:ℝ)
    (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ) (n:ℕ):
    Integrable (fun x=>K.atLevel (L-1) x n) (removeAt μ L):=by
  simp_rw [K.level_next]
  exact ((hi n).mono_measure Measure.restrict_le_self).const_mul _

def peel_expansion (K:KernelData) (μ:Measure ℝ) [IsFiniteMeasure μ]
    {L:ℝ} (hL:0<L) (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ)
    (h:∀ᵐ x ∂μ,x∈Ioc 0 L) (e:Expansion (Contribution K μ L)):
    Expansion (Contribution K (removeAt μ L) (L-1)):=by
  let d:Expansion (K.k L):=Classical.choice (K.expand L hL)
  have he:e.coefficient 0=μ.real {L}*K.D L:=tendsto_nhds_unique e.head (contribution_limit K μ hL h)
  have hd:d.coefficient 0=K.D L:=tendsto_nhds_unique d.head (K.lead L hL)
  let z:=e.subMul d (μ.real {L})
  have hz:z.coefficient 0=0:=by
    change e.coefficient 0-μ.real {L}*d.coefficient 0=0
    rw [he,hd,sub_self]
  have Hfun:(fun n=>time n*(Contribution K μ L n-μ.real {L}*K.k L n))=
      Contribution K (removeAt μ L) (L-1):=by
    funext n
    rw [integral_split K μ L hi n,integrate_next]
    ring
  exact (z.next hz).congr Hfun

-- Conditional on the exact classical pointwise and uniform asymptotics,
-- every arbitrary finite positive-order mixing measure lies on the finite
-- descending integer grid. No atom hypothesis is made.
theorem finite_grid_aux (K:KernelData) (N:ℕ) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (L:ℝ) (hN:L≤N) (hp:∀ᵐ x ∂μ,0<x)
    (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ)
    (e:Expansion (Contribution K μ L)):
    ∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j:=by
  induction N generalizing μ L with
  | zero =>
    have hle:=support_le K μ L hi hp e.head
    filter_upwards [hp,hle] with x hx hxl
    have H:L≤0:=by simpa using hN
    exfalso; linarith
  | succ N ih =>
    have hle:=support_le K μ L hi hp e.head
    by_cases hL:0<L
    · have h:∀ᵐ x ∂μ,x∈Ioc 0 L:=by
        filter_upwards [hp,hle] with x hx hl
        exact ⟨hx,hl⟩
      let e':=peel_expansion K μ hL hi h e
      have hN':L-1≤N:=by norm_num at hN; linarith
      have hr:=ih (removeAt μ L) (L-1) hN' (ae_restrict_of_ae hp)
        (next_integrable K μ L hi) e'
      have HR:∀ᵐ x ∂μ,x∈({L}ᶜ:Set ℝ)→∃ j:ℕ,j<N∧x=L-1-j:=
        (ae_restrict_iff' (measurableSet_singleton L).compl).mp hr
      filter_upwards [HR] with x hx
      by_cases hxL:x=L
      · exact ⟨0,Nat.zero_lt_succ _,by simp [hxL]⟩
      · obtain ⟨j,hj,hxj⟩:=hx (by simpa using hxL)
        refine ⟨j+1,by omega,?_⟩
        rw [hxj,Nat.cast_succ]; ring
    · filter_upwards [hp,hle] with x hx hl
      exfalso; linarith

theorem finite_grid (K:KernelData) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (L:ℝ) (hp:∀ᵐ x ∂μ,0<x)
    (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ)
    (e:Expansion (Contribution K μ L)):
    ∃ N:ℕ,∀ᵐ x ∂μ,∃ j:ℕ,j<N∧x=L-j:=by
  obtain ⟨N,hN⟩:=exists_nat_ge L
  exact ⟨N,finite_grid_aux K N μ L hN hp hi e⟩

lemma top_mass_positive (K:KernelData) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    {L:ℝ} (hp:∀ᵐ x ∂μ,0<x)
    (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ)
    (e:Expansion (Contribution K μ L)) (he:0<e.coefficient 0):
    0<L ∧ 0<μ.real {L}:=by
  have hle:=support_le K μ L hi hp e.head
  have hL:0<L:=by
    by_contra H
    have hfalse:∀ᵐ x:ℝ ∂μ,False:=by
      filter_upwards [hp,hle] with x hx hl
      linarith
    have hz:μ=0:=by simpa using hfalse
    have hp1:μ univ=1:=measure_univ
    rw [hz] at hp1
    simp at hp1
  have h:∀ᵐ x ∂μ,x∈Ioc 0 L:=by
    filter_upwards [hp,hle] with x hx hl
    exact ⟨hx,hl⟩
  have H:=tendsto_nhds_unique e.head (contribution_limit K μ hL h)
  rw [H] at he
  exact ⟨hL,pos_of_mul_pos_left he (K.Dpos L hL).le⟩

end StudentMix
