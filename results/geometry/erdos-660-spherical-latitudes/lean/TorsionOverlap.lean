import TorusTrace
namespace OSP.Erdos660
noncomputable def phaseTrace (C A : ℝ) (u x : ℂ) : ℂ :=
  (C:ℂ)-(A:ℂ)*(u*x+(u*x)⁻¹)

noncomputable def solutions (C A D B : ℝ) (u v : ℂ) (S T : Finset ℂ) : Finset (ℂ × ℂ) := by
  classical
  exact (S.product T).filter (fun xy => phaseTrace C A u xy.1=phaseTrace D B v xy.2)

def torsion (x : ℂ) : Prop := ∃ n : ℕ, 0<n ∧ x^n=1

def coset (C A D B : ℝ) (u v : ℂ) : Prop :=
  ∃ x y : ℂ, torsion x ∧ torsion y ∧
  ∃ s q : ℤ, (s≠0 ∨ q≠0) ∧ ∀ t:ℂ, t≠0 →
    phaseTrace C A u (x*t^s)=phaseTrace D B v (y*t^q)

abbrev BeukersSmythDiamond :=
  ∀ (C A D B : ℝ) (u v : ℂ) (S T : Finset ℂ),
    0<A → 0<B → u≠0 → v≠0 →
    (∀ x∈S,torsion x) → (∀ y∈T,torsion y) →
    ¬coset C A D B u v → (solutions C A D B u v S T).card≤44

theorem no_coset_of_different_pairs {C A D B : ℝ} {u v : ℂ}
    (hu : u≠0) (hv : v≠0) (ha : 0<A) (hb : 0<B) (hd : (C,A)≠(D,B)) :
    ¬coset C A D B u v := by
  rintro ⟨x,y,hx,hy,s,q,hn,H⟩
  have Hx : x≠0 := by
    rintro rfl
    obtain ⟨n,hn,he⟩ := hx
    simp [zero_pow (ne_of_gt hn)] at he
  have Hy : y≠0 := by
    rintro rfl
    obtain ⟨n,hn,he⟩ := hy
    simp [zero_pow (ne_of_gt hn)] at he
  have eqs := equal_torus_laurent_pairs C D A B (u*x) (v*y) (mul_ne_zero hu Hx)
    (mul_ne_zero hv Hy) ha hb s q hn (by
      intro t ht
      simpa only [phaseTrace,←mul_assoc,mul_inv, zpow_neg] using H t ht)
  exact hd (Prod.ext eqs.1 eqs.2)

theorem overlap44 (BS : BeukersSmythDiamond) {C A D B : ℝ} {u v : ℂ}
    (hu : u≠0) (hv : v≠0) (ha : 0<A) (hb : 0<B) (hd : (C,A)≠(D,B))
    (S T : Finset ℂ) (hS : ∀ x∈S,torsion x) (hT : ∀ y∈T,torsion y) :
    letI := Classical.decEq ℂ
    ((S.image (phaseTrace C A u))∩(T.image (phaseTrace D B v))).card≤44 := by
  classical
  have H := BS C A D B u v S T ha hb hu hv hS hT (no_coset_of_different_pairs hu hv ha hb hd)
  refine (Finset.card_le_card (t:=(solutions C A D B u v S T).image (fun xy => phaseTrace C A u xy.1)) ?_).trans (Finset.card_image_le.trans H)
  intro w hw
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hw
  obtain ⟨x,hx,hxw⟩ := Finset.mem_image.mp h1
  obtain ⟨y,hy,hyw⟩ := Finset.mem_image.mp h2
  exact Finset.mem_image.mpr ⟨(x,y),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxw.trans hyw.symm⟩,hxw⟩

#print axioms overlap44
end OSP.Erdos660
