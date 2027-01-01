import Model
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
variable {Γ B : Type*} [AddCommGroup Γ] [NormedCommRing B] [NormedAlgebra ℂ B]
def AlgIdealOn (A P : Set (Γ→ℂ)) : Prop :=
  P⊆A ∧ (0:Γ→ℂ)∈P ∧
  (∀ f g, f∈P → g∈P → f+g∈P) ∧
  (∀ z : ℂ, ∀ f, f∈P → z • f∈P) ∧
  (∀ f g, f∈A → g∈P → f*g∈P)
def PrimeOn (A P : Set (Γ→ℂ)) : Prop :=
  AlgIdealOn A P ∧ P≠A ∧ ∀ f g, f∈A → g∈A → f*g∈P → f∈P ∨ g∈P
def AbsolutelyConvex (A P : Set (Γ→ℂ)) : Prop :=
  ∀ f g, f∈P → g∈A → (∀ γ, ‖g γ‖≤‖f γ‖) → g∈P
variable (D : Data Γ B)
def coeffA : Set (Γ→ℂ) := D.ev '' (D.A:Set B)
def coeffIdeal (P : Ideal B) : Set (Γ→ℂ) := D.ev '' {x : B | x∈D.A ∧ x∈P}
theorem coeffIdeal_mem (P : Ideal B) (x : B) :
    D.ev x∈coeffIdeal D P ↔ x∈D.A ∧ x∈P := by
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [D.inj he] at hy
  · intro hx; exact ⟨x,hx,rfl⟩
theorem prime_separate {a b : B} (h : ∀ k : ℕ, ∀ x : B, b^(k+1)≠a*x) :
    ∃ P : Ideal B, P.IsPrime ∧ a∈P ∧ b∉P := by
  let I := Ideal.span ({a}:Set B)
  have hd : Disjoint (I:Set B) (Submonoid.powers b) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨k,rfl⟩ := hy
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
    cases k with
    | zero =>
      have E : 1=a*y := by simpa using hy
      exact h 0 (y*b) (by simp only [zero_add,pow_one,← mul_assoc,← E,one_mul])
    | succ k => exact h k y hy
  obtain ⟨P,hP,hIP,hdP⟩ := Ideal.exists_le_prime_disjoint (I:=I) _ hd
  refine ⟨P,hP,hIP (Ideal.subset_span (by simp)),?_⟩
  intro hb
  exact Set.disjoint_left.mp hdP hb ⟨1,pow_one _⟩
theorem coeff_prime {P : Ideal B} (hP : P.IsPrime) {b : B}
    (hb : b∈D.A) (hb' : b∉P) : PrimeOn (coeffA D) (coeffIdeal D P) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx.1,rfl⟩
  · exact ⟨0,⟨D.A.zero_mem,P.zero_mem⟩,map_zero D.ev⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,⟨D.A.add_mem hx.1 hy.1,P.add_mem hx.2 hy.2⟩,map_add D.ev x y⟩
  · rintro z _ ⟨x,hx,rfl⟩
    refine ⟨z•x,⟨?_,?_⟩,map_smul D.ev z x⟩
    · rw [Algebra.smul_def]; exact D.A.mul_mem_left _ hx.1
    · rw [Algebra.smul_def]; exact P.mul_mem_left _ hx.2
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,⟨D.A.mul_mem_left _ hy.1,P.mul_mem_left _ hy.2⟩,map_mul D.ev x y⟩
  · intro he
    have H : D.ev b∈coeffIdeal D P := he.symm ▸ (show D.ev b∈coeffA D from ⟨b,hb,rfl⟩)
    exact hb' ((coeffIdeal_mem D P b).1 H).2
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ H
    rw [← map_mul] at H
    rcases hP.mem_or_mem ((coeffIdeal_mem D P (x*y)).1 H).2 with hx'|hy'
    · exact Or.inl ((coeffIdeal_mem D P x).2 ⟨hx,hx'⟩)
    · exact Or.inr ((coeffIdeal_mem D P y).2 ⟨hy,hy'⟩)
theorem finite_divide [Finite Γ] {P : Set (Γ→ℂ)} (hP : AlgIdealOn (coeffA D) P) :
    AbsolutelyConvex (coeffA D) P := by
  letI := Fintype.ofFinite Γ
  intro f g hf hg hle
  let h : Γ→ℂ := fun γ => g γ/f γ
  have hh : h∈coeffA D := ⟨synth D Finset.univ h,synth_mem D _ _,by funext γ; simp [synth_ev]⟩
  have he : h*f=g := by
    funext γ
    change g γ / f γ * f γ = g γ
    by_cases hz : f γ=0
    · have hgz : g γ=0 := by
        have := hle γ
        rw [hz,norm_zero] at this
        exact norm_le_zero_iff.mp this
      simp [hz,hgz]
    · field_simp
  rw [← he]
  exact hP.2.2.2.2 h f hh hf
theorem dense_prime {a : B} {P : Ideal B} (ha : a∈D.A) (haP : a∈P)
    (hane : ∀ γ, D.ev a γ ≠ 0) : (D.A:Set B) ⊆ closure ((D.A:Set B) ∩ (P:Set B)) := by
  have H (x : B) (hx : x∈D.A) (hs : {γ | D.ev x γ ≠ 0}.Finite) : x∈P := by
    let s := hs.toFinset
    let z := synth D s (fun γ => D.ev x γ/D.ev a γ)
    have he : x=a*z := by
      apply D.inj; funext γ
      rw [ev_mul,synth_ev]
      split_ifs with h
      · field_simp [hane γ]
      · have hz : D.ev x γ=0 := by
          by_contra hn
          exact h (hs.mem_toFinset.mpr hn)
        simp [hz]
    rw [he]; exact P.mul_mem_right _ haP
  intro x hx
  apply closure_mono _ (D.dense_finite x hx)
  rintro y ⟨hy,hs⟩
  exact ⟨hy,H y hy hs⟩
end
end Dales
