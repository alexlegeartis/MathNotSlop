import Endpoint
open scoped BigOperators
namespace LocalRenyi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Colorable (adj : ι → Finset ι) (s : Finset ι) (m : ι → ℕ) (K : ℕ) : Prop :=
  ∃ f : Fin K → Finset ι,
    (∀ k,f k⊆s) ∧
    (∀ k,∀ j∈f k,∀ j'∈f k,j≠j' → j'∉adj j) ∧
    ∀ j∈s,(∑ k, if j∈f k then (1:ℕ) else 0)=m j

def PerfectOn (adj : ι → Finset ι) (s : Finset ι) : Prop :=
  ∀ t⊆s, ∀ K : ℕ, (∀ c⊆t, Clique adj c → c.card≤K) →
    Colorable adj t (fun _=>1) K

/-- Weighted form of Lovász's replication theorem, applied to induced subgraphs. -/
def ReplicationTheorem (adj : ι → Finset ι) : Prop :=
  ∀ s, PerfectOn adj s → ∀ (m : ι → ℕ) (K : ℕ),
    (∀ c⊆s, Clique adj c → ∑ j∈c,m j≤K) → Colorable adj s m K

noncomputable def normalized (m : ι → ℕ) (M : ℕ) (j : ι) : ℝ := (m j:ℝ)/M

noncomputable def colors_of_local_perfect (adj : ι → Finset ι)
    (notSelf : ∀ i,i∉adj i) (sym : ∀ {i j}, j∈adj i → i∈adj j)
    (perfect : ∀ i, PerfectOn adj (adj i)) (lovasz : ReplicationTheorem adj)
    (m : ι→ℕ) (M : ℕ) (hM : 0<M) (pack : Packing adj (normalized m M)) :
    NeighborColors adj (normalized m M) := by
  classical
  intro i
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have mi : m i≤M := by
    have cl : Clique adj {i} := by simp [Clique]
    have h := pack.2 {i} cl
    simp only [Finset.sum_singleton, normalized] at h
    have H := (div_le_iff₀ hMR).1 h
    rw [one_mul] at H
    exact_mod_cast H
  have cap : ∀ c⊆adj i,Clique adj c → ∑ j∈c,m j≤M-m i := by
    intro c hsub hc
    have C : i ∉ c := fun h=>notSelf i (hsub h)
    have Ci : Clique adj (insert i c) := by
      intro j hj j' hj' hn
      by_cases hji : j=i
      · subst j
        exact hsub ((Finset.mem_insert.1 hj').resolve_left (Ne.symm hn))
      · have jj := (Finset.mem_insert.1 hj).resolve_left hji
        by_cases hj'i : j'=i
        · subst j'
          exact sym (hsub jj)
        · exact hc j jj j' ((Finset.mem_insert.1 hj').resolve_left hj'i) hn
    have h := pack.2 (insert i c) Ci
    simp only [Finset.sum_insert C, normalized, ← Finset.sum_div, ←add_div] at h
    have H := (div_le_iff₀ hMR).1 h
    rw [one_mul] at H
    rw [add_comm] at H
    exact Nat.le_sub_of_add_le (by exact_mod_cast H)
  let H := lovasz (adj i) (perfect i) m (M-m i) cap
  let f := Classical.choose H
  have hf := Classical.choose_spec H
  refine ⟨M-m i, 1/(M:ℝ), by positivity, f, hf.1, hf.2.1, ?_, ?_⟩
  · intro j hj
    have h := hf.2.2 j hj
    have hR : (∑ k, if j∈f k then (1:ℝ) else 0) = (m j:ℝ) := by exact_mod_cast h
    rw [hR]
    simp [normalized, div_eq_mul_inv, mul_comm]
  · change (m i:ℝ)/M+1/(M:ℝ)*((M-m i:ℕ):ℝ) ≤ 1
    push_cast [Nat.cast_sub mi]
    field_simp
    ring_nf
    rfl

theorem locally_perfect_renyi (adj : ι → Finset ι)
    (notSelf : ∀ i,i∉adj i) (sym : ∀ {i j},j∈adj i→i∈adj j)
    (perfect : ∀ i,PerfectOn adj (adj i)) (lovasz : ReplicationTheorem adj)
    (m : ι→ℕ) (M : ℕ) (hM : 0<M)
    (A C S Sigma : ℝ) (θ : ℝ→ℝ)
    (rational_optimum : Packing adj (normalized m M) ∧ ∑ i,normalized m M i=A)
    (hA : 0<A)
    (half_pos : 0<θ (1/2))
    (projection_formula : 1/θ (1/2)=sSup (ProjectionLevels adj))
    (monotone : ∀ {x y : ℝ}, 0≤x → x≤y → y≤2 → θ x≤θ y)
    (upper : ∀ x,0≤x → x≤2 → θ x≤A)
    (holevo : θ 1=Real.exp (C*Real.log 2)) (simulation : θ 2=Sigma)
    (chain₁ : C≤S) (chain₂ : S≤Real.log Sigma/Real.log 2) :
    (∀ x,1/2≤x → x≤2 → θ x=A) ∧
      C=Real.log A/Real.log 2 ∧ S=Real.log A/Real.log 2 ∧
      Real.log Sigma/Real.log 2=Real.log A/Real.log 2 := by
  exact locallyPerfect_result adj notSelf _ rational_optimum.1
    (colors_of_local_perfect adj notSelf sym perfect lovasz m M hM rational_optimum.1)
    A C S Sigma θ hA rational_optimum.2 half_pos projection_formula monotone upper holevo
    simulation chain₁ chain₂

#print axioms locally_perfect_renyi
end LocalRenyi
