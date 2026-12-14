import Codegrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ} {ρ : Type*} [DecidableEq ρ]

def hasDisjointRadiusCollision (R : Finset (Fin n) → ρ) (x : Fin 6 → Fin n) : Prop :=
  Function.Injective x ∧ R {x 0,x 1,x 2} = R {x 3,x 4,x 5}

theorem six_roles_fixed (R : Finset (Fin n) → ρ)
    (circle : ∀ (a b : Fin n) (r : ρ), a ≠ b →
      (Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ R {z,a,b} = r)).card ≤ 2)
    (S : Finset (Fin 6 → Fin n)) (H : ∀ x ∈ S, hasDisjointRadiusCollision R x)
    (I : Finset (Fin 6)) (k : Fin 6) (hk : k ∉ I) (a : Fin 6 → Fin n)
    (fixed : ∀ x ∈ S, ∀ i ∈ I, x i = a i) :
    S.card ≤ 2*n^(6-(I.card+1)) := by
  apply count_completions S I k hk a 2 fixed
  intro x hx
  have ⟨hi,hr⟩ := H x hx
  fin_cases k
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 1 ∧ z ≠ x 2 ∧ R {z,x 1,x 2} = R {x 3,x 4,x 5}),
        circle (x 1) (x 2) (R {x 3,x 4,x 5}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 1 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 2 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 1 (by decide), ← E 2 (by decide),
        ← E 3 (by decide), ← E 4 (by decide), ← E 5 (by decide)]
      change R {y 0,y 1,y 2} = R {y 3,y 4,y 5}
      convert jr using 2 <;> ext u <;> simp <;> tauto
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 0 ∧ z ≠ x 2 ∧ R {z,x 0,x 2} = R {x 3,x 4,x 5}),
        circle (x 0) (x 2) (R {x 3,x 4,x 5}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 0 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 2 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 0 (by decide), ← E 2 (by decide),
        ← E 3 (by decide), ← E 4 (by decide), ← E 5 (by decide)]
      change R {y 1,y 0,y 2} = R {y 3,y 4,y 5}
      convert jr using 2 <;> ext u <;> simp <;> tauto
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 0 ∧ z ≠ x 1 ∧ R {z,x 0,x 1} = R {x 3,x 4,x 5}),
        circle (x 0) (x 1) (R {x 3,x 4,x 5}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 0 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 1 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 0 (by decide), ← E 1 (by decide),
        ← E 3 (by decide), ← E 4 (by decide), ← E 5 (by decide)]
      change R {y 2,y 0,y 1} = R {y 3,y 4,y 5}
      convert jr using 2 <;> ext u <;> simp <;> tauto
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 4 ∧ z ≠ x 5 ∧ R {z,x 4,x 5} = R {x 0,x 1,x 2}),
        circle (x 4) (x 5) (R {x 0,x 1,x 2}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 4 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 5 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 4 (by decide), ← E 5 (by decide),
        ← E 0 (by decide), ← E 1 (by decide), ← E 2 (by decide)]
      change R {y 3,y 4,y 5} = R {y 0,y 1,y 2}
      convert jr.symm using 2 <;> ext u <;> simp <;> tauto
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 3 ∧ z ≠ x 5 ∧ R {z,x 3,x 5} = R {x 0,x 1,x 2}),
        circle (x 3) (x 5) (R {x 0,x 1,x 2}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 3 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 5 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 3 (by decide), ← E 5 (by decide),
        ← E 0 (by decide), ← E 1 (by decide), ← E 2 (by decide)]
      change R {y 4,y 3,y 5} = R {y 0,y 1,y 2}
      convert jr.symm using 2 <;> ext u <;> simp <;> tauto
  · refine ⟨Finset.univ.filter (fun z => z ≠ x 3 ∧ z ≠ x 4 ∧ R {z,x 3,x 4} = R {x 0,x 1,x 2}),
        circle (x 3) (x 4) (R {x 0,x 1,x 2}) (hi.ne (by decide)), ?_⟩
    intro y hy E
    have ⟨jy,jr⟩ := H y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [← E 3 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 4 (by decide)]
      exact jy.ne (by decide)
    · rw [← E 3 (by decide), ← E 4 (by decide),
        ← E 0 (by decide), ← E 1 (by decide), ← E 2 (by decide)]
      change R {y 5,y 3,y 4} = R {y 0,y 1,y 2}
      convert jr.symm using 2 <;> ext u <;> simp <;> tauto

#print axioms six_roles_fixed
end
end OSP.Erdos827
