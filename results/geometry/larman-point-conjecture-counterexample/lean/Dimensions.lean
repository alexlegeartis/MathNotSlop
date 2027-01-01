import EuclidClaims
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap
open scoped InnerProductSpace
namespace Larman
noncomputable section

def perpSpan {j : ℕ} (v : Fin j → E4) : Submodule ℝ E4 :=
  (Submodule.span ℝ (Set.range v))ᗮ
lemma perpSpan_mem {j : ℕ} (v : Fin j → E4) (x : E4) :
    x∈perpSpan v ↔ ∀ i, ⟪x,v i⟫_ℝ=0 := by
  unfold perpSpan
  rw [Submodule.mem_orthogonal']
  constructor
  · intro H i
    exact H _ (Submodule.subset_span (Set.mem_range_self i))
  · intro H y hy
    have le : Submodule.span ℝ (Set.range v) ≤ (innerSL ℝ x).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact H i
    exact le hy
lemma perpSpan_finrank {j : ℕ} {v : Fin j→ E4}
    (hne : ∀ i, v i≠0) (horth : Pairwise fun i l => ⟪v i,v l⟫_ℝ=0) :
    Module.finrank ℝ (perpSpan v) = 4-j := by
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have H := (Submodule.span ℝ (Set.range v)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hli] at H
  have hh : Module.finrank ℝ E4=4 := by simp [E4]
  rw [hh,Fintype.card_fin] at H
  unfold perpSpan
  omega
lemma mirror_dim {u n : E4} (hu : u≠0) (hn : ⟪n,n⟫_ℝ=1) (hnu : ⟪n,u⟫_ℝ=0) :
    Module.finrank ℝ (perpSpan ![u,n])=2 := by
  have hne : n≠0 := by intro H; simp [H] at hn
  have hun : ⟪u,n⟫_ℝ=0 := by rwa [real_inner_comm]
  apply perpSpan_finrank
  · intro i
    fin_cases i <;> first | simpa using hu | simpa using hne
  · intro i l hil
    fin_cases i <;> fin_cases l <;> simp_all
lemma axis_dim {u n m : E4} (hu : u≠0) (hn : ⟪n,n⟫_ℝ=1) (hm : ⟪m,m⟫_ℝ=1)
    (hnu : ⟪n,u⟫_ℝ=0) (hmu : ⟪m,u⟫_ℝ=0) (hnm : ⟪n,m⟫_ℝ=0) :
    Module.finrank ℝ (perpSpan ![u,n,m])=1 := by
  have hn0 : n≠0 := by intro H; simp [H] at hn
  have hm0 : m≠0 := by intro H; simp [H] at hm
  have hun : ⟪u,n⟫_ℝ=0 := by rwa [real_inner_comm]
  have hum : ⟪u,m⟫_ℝ=0 := by rwa [real_inner_comm]
  have hmn : ⟪m,n⟫_ℝ=0 := by rwa [real_inner_comm]
  apply perpSpan_finrank
  · intro i
    fin_cases i <;> first | simpa using hu | simpa using hn0 | simpa using hm0
  · intro i l hil
    fin_cases i <;> fin_cases l <;> simp_all
lemma mirror_dir_iff (u n : E4) (x z : E4) :
    x-z∈perpSpan ![u,n] ↔ ⟪x,u⟫_ℝ=⟪z,u⟫_ℝ ∧ ⟪x,n⟫_ℝ=⟪z,n⟫_ℝ := by
  rw [perpSpan_mem]
  constructor
  · intro H
    have H0 := H 0
    have H1 := H 1
    simp [inner_sub_left,sub_eq_zero] at H0 H1
    exact ⟨H0,H1⟩
  · rintro ⟨H1,H2⟩ i
    fin_cases i <;> simp [H1,H2,inner_sub_left]
lemma axis_dir_iff (u n m : E4) (x z : E4) :
    x-z∈perpSpan ![u,n,m] ↔
      ⟪x,u⟫_ℝ=⟪z,u⟫_ℝ ∧ ⟪x,n⟫_ℝ=⟪z,n⟫_ℝ ∧ ⟪x,m⟫_ℝ=⟪z,m⟫_ℝ := by
  rw [perpSpan_mem]
  constructor
  · intro H
    have H0 := H 0
    have H1 := H 1
    have H2 := H 2
    simp [inner_sub_left,sub_eq_zero] at H0 H1 H2
    exact ⟨H0,H1,H2⟩
  · rintro ⟨H1,H2,H3⟩ i
    fin_cases i <;> simp [H1,H2,H3,inner_sub_left]

theorem mirror_affine_plane {u n : E4} {c k : ℝ} (hu : u≠0)
    (H : MirrorE KE u c n k) :
    ∃ z : E4, ⟪z,u⟫_ℝ=c ∧ ⟪z,n⟫_ℝ=k ∧ Module.finrank ℝ (perpSpan ![u,n])=2 ∧
      ∀ x, (⟪x,u⟫_ℝ=c ∧ reflE n k x=x) ↔ x-z∈perpSpan ![u,n] := by
  obtain ⟨u0,rfl⟩ := e.surjective u
  obtain ⟨n0,rfl⟩ := e.surjective n
  have H0 := (mirror_transfer _ _ _ _).mpr H
  have hu0 : u0≠0 := by intro h; apply hu; rw [h,map_zero]
  obtain ⟨z,hzu,hzn⟩ := fixed_plane_nonempty hu0 H0.1 H0.2.1 c k
  refine ⟨e z,by rwa [coord_inner],by rwa [coord_inner],mirror_dim hu H.1 H.2.1,?_⟩
  intro x
  obtain ⟨x0,rfl⟩ := e.surjective x
  rw [← refl_transfer, e.injective.eq_iff, fixed_refl H0.1,
      mirror_dir_iff,coord_inner,coord_inner,coord_inner,coord_inner,hzu,hzn]

theorem sections_half_turn_E (u : E4) (c : ℝ) (hu : u≠0) :
    ∃ n m z : E4, MirrorE KE u c n 0 ∧ MirrorE KE u c m 0 ∧ ⟪n,m⟫_ℝ=0 ∧
      ⟪z,u⟫_ℝ=c ∧ ⟪z,n⟫_ℝ=0 ∧ ⟪z,m⟫_ℝ=0 ∧ Module.finrank ℝ (perpSpan ![u,n,m])=1 ∧
      ∀ x, ⟪x,u⟫_ℝ=c →
        (x∈KE ↔ reflE m 0 (reflE n 0 x)∈KE) ∧
        ((reflE m 0 (reflE n 0 x)=x) ↔ x-z∈perpSpan ![u,n,m]) := by
  obtain ⟨u0,rfl⟩ := e.surjective u
  have hu0 : u0≠0 := by intro H; apply hu; rw [H,map_zero]
  obtain ⟨n,m,hn,hm,H⟩ := two_mirrors u0 c
  let z0 := (c/dot u0 u0) • u0
  have hz : dot z0 u0=c := by unfold z0; rw [dot_smul_left,div_mul_cancel₀ _ (dot_pos hu0).ne']
  have hzn : dot z0 n=0 := by unfold z0; rw [dot_smul_left,dot_comm u0 n,hn.2.1,mul_zero]
  have hzm : dot z0 m=0 := by unfold z0; rw [dot_smul_left,dot_comm u0 m,hm.2.1,mul_zero]
  refine ⟨e n,e m,e z0,(mirror_transfer _ _ _ _).mp hn,(mirror_transfer _ _ _ _).mp hm,
    by rwa [coord_inner],by rwa [coord_inner],by rwa [coord_inner],by rwa [coord_inner],?_,?_⟩
  · exact axis_dim hu (by rw [coord_inner]; exact hn.1) (by rw [coord_inner]; exact hm.1)
      (by rw [coord_inner]; exact hn.2.1) (by rw [coord_inner]; exact hm.2.1) (by rwa [coord_inner])
  · intro x hx
    obtain ⟨x0,rfl⟩ := e.surjective x
    rw [coord_inner] at hx
    have hc := half_turn hn hm H x0 hx
    dsimp only at hc
    rw [← refl_transfer,← refl_transfer,mem_KE,mem_KE,axis_dir_iff]
    simp only [coord_inner,hz,hzn,hzm,hx,true_and]
    exact ⟨hc.1,by rw [e.injective.eq_iff]; exact hc.2.2.2.2.2.2⟩
end
end Larman
