import Shift
import Parent
namespace Katona
noncomputable section
def orbSet (r : ℕ) (x : Ω) := Set.range (fun g : G r => shift r g x)
lemma orbNE (r : ℕ) (x : Ω) : (orbSet r x).Nonempty := ⟨x,1,shift_one r x⟩
def repPt (r : ℕ) (x : Ω) := (orbNE r x).choose
lemma rep_eq (r : ℕ) (x : Ω) (g : G r) : repPt r (shift r g x) = repPt r x := by
  have h : orbSet r (shift r g x) = orbSet r x := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u*g,shift_mul r u g x⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u*g⁻¹,by change shift r (u*g⁻¹) (shift r g x) = shift r u x; rw [shift_mul,shift_inv]⟩
  exact (show ∀ A B : Set Ω, A = B → ∀ (ha : A.Nonempty) (hb : B.Nonempty),
    ha.choose = hb.choose from by intro A B e; subst B; intros; rfl) _ _ h (orbNE _ _) (orbNE _ _)
lemma coord_ex (r : ℕ) (x : Ω) : ∃ g : G r, shift r g (repPt r x) = x := by
  obtain ⟨g,hg⟩ := (show ∃ g : G r, shift r g x = repPt r x from (orbNE r x).choose_spec)
  exact ⟨g⁻¹,by rw [← hg,shift_inv]⟩
def coord (r : ℕ) (x : Ω) := (coord_ex r x).choose
lemma coord_spec (r : ℕ) (x : Ω) : shift r (coord r x) (repPt r x) = x :=
  (coord_ex r x).choose_spec
lemma coord_eq (r : ℕ) (x : Ω) (hx : x ∈ free r) (g : G r) :
    coord r (shift r g x) = g * coord r x := by
  have h := coord_spec r (shift r g x)
  rw [rep_eq] at h
  have ht : shift r (coord r x)⁻¹ x = repPt r x :=
    (congrArg (shift r (coord r x)⁻¹) (coord_spec r x)).symm.trans (shift_inv _ _ _)
  have e := hx (g⁻¹ * (coord r (shift r g x) * (coord r x)⁻¹))
    (by rw [shift_mul,shift_mul,ht,h,shift_inv])
  exact (eq_mul_inv_iff_mul_eq.mp (inv_mul_eq_one.mp e)).symm
def orbitParent (r : ℕ) (x : Ω) := shift r (parentWord (coord r x)) (repPt r x)
lemma orbit_step (r : ℕ) (x : Ω) (hx : x ∈ free r) (s : Gen r) :
    orbitParent r (shift r (gen r s) x) = x ∨ orbitParent r x = shift r (gen r s) x := by
  unfold orbitParent
  rw [coord_eq r x hx,rep_eq]
  have hh : parentWord (gen r s * coord r x) = coord r x ∨
      parentWord (coord r x) = gen r s * coord r x := parent_step s _
  rcases hh with h|h
  · left; rw [h,coord_spec]
  · right; rw [h,shift_mul,coord_spec]
end
end Katona
