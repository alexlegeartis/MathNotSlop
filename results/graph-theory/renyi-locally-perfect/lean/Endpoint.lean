import MatrixBridge
open scoped BigOperators Matrix
namespace LocalRenyi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Clique (adj : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ i∈s, ∀ j∈s, i≠j → j∈adj i

def Packing (adj : ι → Finset ι) (a : ι → ℝ) : Prop :=
  (∀ i,0≤a i) ∧ ∀ s, Clique adj s → ∑ j∈s,a j≤1

structure ColorWitness (adj : ι → Finset ι) (a : ι→ℝ) (i : ι) where
  m : ℕ
  width : ℝ
  width_nonneg : 0≤width
  fiber : Fin m → Finset ι
  subN : ∀ k,fiber k⊆adj i
  indep : ∀ k,∀ j∈fiber k,∀ j'∈fiber k,j≠j' → j'∉adj j
  count : ∀ j,j∈adj i → a j=width*(∑ k, if j∈fiber k then (1:ℝ) else 0)
  budget : a i+width*m≤1

/-- Weighted neighbor color classes for one fractional packing. -/
def NeighborColors (adj : ι → Finset ι) (a : ι→ℝ) := ∀ i,ColorWitness adj a i

def Representation (adj : ι → Finset ι) {n : ℕ} (P : ι → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i,(P i)ᴴ=P i ∧ P i*P i=P i ∧ P i≠0) ∧
  ∀ i j,i≠j → j∉adj i → P j*P i=0

/-- Positive-definite, Hermitian, Hilbert–Schmidt-unit matrices are exactly
the positive square roots of faithful trace-one centers. -/
def CenterRoot {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Xᴴ=X ∧ (∀ v : Fin n → ℂ, v≠0 →
     0 < (∑ i, star (v i) * ∑ j,X i j * v j).re) ∧ hsNorm X=1

def ProjectionLevels (adj : ι → Finset ι) : Set ℝ :=
  { q | ∃ (n : ℕ) (P : ι → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
      0<n ∧ Representation adj P ∧ CenterRoot X ∧ ∀ i,q≤hsNorm (P i * X * P i)^2 }

/-- Lower and matching upper bounds, assembled from the matrix certificate
and the published order-one-half projection formula, sandwich, and operational identities. -/
theorem locallyPerfect_result (adj : ι → Finset ι) (notSelf : ∀ i,i∉adj i)
    (a : ι→ℝ) (pack : Packing adj a) (colors : NeighborColors adj a)
    (A C S Sigma : ℝ) (θ : ℝ → ℝ)
    (hA : 0<A) (sumA : ∑ i,a i=A)
    (half_pos : 0<θ (1/2))
    (projection_formula : 1/θ (1/2)=sSup (ProjectionLevels adj))
    (monotone : ∀ {x y : ℝ}, 0≤x → x≤y → y≤2 → θ x≤θ y)
    (upper : ∀ x,0≤x → x≤2 → θ x≤A)
    (holevo : θ 1=Real.exp (C*Real.log 2))
    (simulation : θ 2=Sigma)
    (chain₁ : C≤S) (chain₂ : S≤Real.log Sigma/Real.log 2) :
    (∀ x,1/2≤x → x≤2 → θ x=A) ∧
      C=Real.log A/Real.log 2 ∧ S=Real.log A/Real.log 2 ∧
      Real.log Sigma/Real.log 2=Real.log A/Real.log 2 := by
  have b (q : ℝ) (hq : q∈ProjectionLevels adj) : q≤1/A := by
    obtain ⟨n,P,X,_,⟨ps,orth⟩,⟨_,_,hX⟩,hQ⟩ := hq
    obtain ⟨i,_,h⟩ := matrix_projection_bound a pack.1 (sumA ▸ hA)
      P (fun i=>(ps i).1) (fun i=>(ps i).2.1) adj notSelf orth
      (fun i=>(colors i).width) (fun i=>(colors i).width_nonneg)
      (fun i=>(colors i).fiber) (fun i=>(colors i).subN)
      (fun i=>(colors i).indep) (fun i=>(colors i).count)
      (fun i=>by simpa using (colors i).budget) X hX
    exact (hQ i).trans (sumA ▸ h)
  have B : sSup (ProjectionLevels adj) ≤ 1/A := by
    by_cases h : (ProjectionLevels adj).Nonempty
    · exact csSup_le h b
    · have hE : ProjectionLevels adj = ∅ := Set.not_nonempty_iff_eq_empty.1 h
      simp only [hE,Real.sSup_empty]
      positivity
  rw [←projection_formula] at B
  have lower : A≤θ (1/2) := (inv_le_inv₀ half_pos hA).1 (by simpa only [one_div] using B)
  have rad (x : ℝ) (hx : 1/2≤x) (hx' : x≤2) : θ x=A :=
    le_antisymm (upper x (by linarith) hx') (lower.trans (monotone (by norm_num) hx hx'))
  have h1 := rad 1 (by norm_num) (by norm_num)
  have h2 := rad 2 (by norm_num) le_rfl
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [holevo] at h1
  have hC : C=Real.log A/Real.log 2 := by
    apply (eq_div_iff hlog).2
    simpa only [Real.log_exp] using congrArg Real.log h1
  have hS : Real.log Sigma/Real.log 2=Real.log A/Real.log 2 := by rw [←simulation,h2]
  exact ⟨rad,hC,le_antisymm (chain₂.trans_eq hS) (hC.symm.trans_le chain₁),hS⟩

#print axioms locallyPerfect_result
end LocalRenyi
