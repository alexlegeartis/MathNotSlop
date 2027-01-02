import Base
namespace PlanarJohn
abbrev Plane := ℝ × ℝ
def quad (a b c : ℝ) (x : Plane) := a*x.1^2 + 2*b*x.1*x.2 + c*x.2^2
def JohnInput : Prop :=
  ∀ K : Set Plane, IsCompact K → Convex ℝ K → (0:Plane) ∈ interior K →
    (∀ x, x ∈ K → -x ∈ K) →
    ∃ a b c : ℝ, 0 < a ∧ 0 < a*c-b^2 ∧
      ∀ R : Plane →ₗ[ℝ] Plane, Function.Involutive R →
        (∀ x, R x ∈ K ↔ x ∈ K) → ∀ x, quad a b c (R x) = quad a b c x

lemma ellipse (john : JohnInput) (F : Plane → ℝ)
    (hp : ∀ x, x ≠ 0 → 0 < F x)
    (hom : ∀ t : ℝ, ∀ x, F (t • x) = |t| *F x)
    (hc : IsCompact {x | F x ≤ 1}) (hv : Convex ℝ {x | F x ≤ 1})
    (hi : (0:Plane) ∈ interior {x | F x ≤ 1})
    (trans : ∀ x y, F x = 1 → F y = 1 →
      ∃ R : Plane →ₗ[ℝ] Plane, Function.Involutive R ∧ (∀ z, F (R z) = F z) ∧ R x = y) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < a*c-b^2 ∧ ∀ x, F x ^ 2 = quad a b c x := by
  have hs : ∀ x, F x ≤ 1 → F (-x) ≤ 1 := by
    intro x hx
    simpa using (hom (-1) x).trans_le (by simpa using hx)
  obtain ⟨a,b,c,ha,hd,H⟩ := john _ hc hv hi hs
  have sq (t : ℝ) (x : Plane) : quad a b c (t • x) = t^2 * quad a b c x := by
    simp [quad]; ring
  let u : Plane := (1,0)
  have hu : 0 < F u := hp u (by simp [u])
  have unit (x : Plane) (h : 0 < F x) : F ((F x)⁻¹ • x) = 1 := by
    rw [hom, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  let k := (F u)⁻¹^2 * a
  have hk : 0 < k := by unfold k; positivity
  have eq (x : Plane) : quad a b c x = k * F x ^ 2 := by
    by_cases h : x = 0
    · have h0 : F 0 = 0 := by simpa using hom 0 u
      simp [h,h0,quad]
    have hx := hp x h
    obtain ⟨R,hr,hf,he⟩ := trans _ _ (unit x hx) (unit u hu)
    have hh := H R hr (fun z => by simp [hf]) ((F x)⁻¹ • x)
    rw [he, sq, sq, show quad a b c u = a by simp [quad,u]] at hh
    change k = (F x)⁻¹^2 * quad a b c x at hh
    rw [hh]
    field_simp
  refine ⟨a/k,b/k,c/k,div_pos ha hk,?_,?_⟩
  · have E : a/k*(c/k)-(b/k)^2=(a*c-b^2)/k^2 := by field_simp [hk.ne'] <;> ring
    rw [E]
    exact div_pos hd (sq_pos_of_pos hk)
  · intro x
    have e := eq x
    unfold quad at e ⊢
    field_simp
    <;> linarith
end PlanarJohn
