import Torus
namespace OSP.Erdos660

theorem equal_torus_laurent_pairs (C D A B : ℝ) (u v : ℂ)
    (hu : u≠0) (hv : v≠0) (ha : 0<A) (hb : 0<B)
    (s q : ℤ) (hn : s≠0 ∨ q≠0)
    (H : ∀ t:ℂ, t≠0 →
       (C:ℂ)-(A:ℂ)*(u*t^s+u⁻¹*t^(-s)) =
       (D:ℂ)-(B:ℂ)*(v*t^q+v⁻¹*t^(-q))) :
    C=D ∧ A=B := by
  have ha' : (A:ℂ)≠0 := by exact_mod_cast (ne_of_gt ha)
  have hb' : (B:ℂ)≠0 := by exact_mod_cast (ne_of_gt hb)
  obtain ⟨HC,Hab,_⟩ := trace_coset_coefficients s q (C:ℂ) (D:ℂ)
    ((A:ℂ)*u) ((A:ℂ)*u⁻¹) ((B:ℂ)*v) ((B:ℂ)*v⁻¹)
    (mul_ne_zero ha' hu) (mul_ne_zero ha' (inv_ne_zero hu))
    (mul_ne_zero hb' hv) (mul_ne_zero hb' (inv_ne_zero hv)) hn
    (by intro t ht; simpa only [mul_add,mul_assoc] using H t ht)
  have h1 : (A:ℂ)*u*((A:ℂ)*u⁻¹) = (A:ℂ)^2 := by field_simp [hu]
  have h2 : (B:ℂ)*v*((B:ℂ)*v⁻¹) = (B:ℂ)^2 := by field_simp [hv]
  rw [h1,h2] at Hab
  have Hsq : A^2=B^2 := by exact_mod_cast Hab
  exact ⟨by exact_mod_cast HC,by nlinarith⟩

#print axioms equal_torus_laurent_pairs
end OSP.Erdos660
