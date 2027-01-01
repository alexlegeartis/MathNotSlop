import Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace FromHH
open Set Finset MeasureTheory intervalIntegral

noncomputable def addJet (f g : Jet) : Jet := fun j x ↦ f j x+g j x

theorem smooth_add (f g : Jet) (hf : Smooth f) (hg : Smooth g) : Smooth (addJet f g) :=
  fun j x hx ↦ (hf j x hx).add (hg j x hx)

theorem U_add (f g : Jet) (k : ℕ) : U (addJet f g) k=U f k+U g k := by
  simp only [U,addJet,mul_add,Finset.sum_add_distrib]
  ring

theorem L_add (f g : Jet) (k : ℕ) : L (addJet f g) k=L f k+L g k := by
  simp only [L,addJet,mul_add,Finset.sum_add_distrib]
  ring

theorem nested_add (f g : Jet) (hf : Nested f) (hg : Nested g) : Nested (addJet f g) := by
  intro k hk; rw [L_add,L_add,U_add,U_add]
  exact ⟨add_le_add (hf k hk).1 (hg k hk).1,add_le_add (hf k hk).2 (hg k hk).2⟩

noncomputable def polyJet (A B C : ℝ) : Jet
  | 0 => fun x ↦ A+B*x+C*x^2
  | 1 => fun x ↦ B+2*C*x
  | 2 => fun _ ↦ 2*C
  | _+3 => fun _ ↦ 0

theorem poly_high (A B C : ℝ) {j : ℕ} (hj : 3≤j) (x : ℝ) : polyJet A B C j x=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]; rfl

theorem poly_deriv (A B C : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (polyJet A B C j) (polyJet A B C (j+1) x) x := by
  rcases j with _|_|_|j
  · have H := ((hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul B)).add
      (((hasDerivAt_id x).pow 2).const_mul C)
    change HasDerivAt (polyJet A B C 0) (0+B*1+C*((2:ℝ)*x^(2-1)*1)) x at H
    have he : 0+B*1+C*((2:ℝ)*x^(2-1)*1)=polyJet A B C 1 x := by simp [polyJet] <;> ring
    rwa [he] at H
  · have H := (hasDerivAt_const x B).add ((hasDerivAt_id x).const_mul (2*C))
    change HasDerivAt (polyJet A B C 1) (0+(2*C)*1) x at H
    have he : 0+(2*C)*1=polyJet A B C 2 x := by simp [polyJet]
    rwa [he] at H
  · simpa [polyJet] using (hasDerivAt_const x (2*C))
  · have h1 : polyJet A B C (j+1+1+1)=(fun _ ↦ 0) := by ext t; exact poly_high A B C (by omega) t
    rw [h1,poly_high A B C (by omega)]
    exact hasDerivAt_const x 0

theorem poly_smooth (A B C : ℝ) : Smooth (polyJet A B C) :=
  fun j x _ ↦ (poly_deriv A B C j x).hasDerivWithinAt

theorem poly_steps (A B C : ℝ) {k : ℕ} (hk : 1≤k) :
    U (polyJet A B C) (k+1)=U (polyJet A B C) k ∧
    L (polyJet A B C) (k+1)=L (polyJet A B C) k := by
  by_cases he : k=1
  · subst k
    have H := upper_step (polyJet A B C) (k:=1) (by omega)
    have G := lower_step (polyJet A B C) (k:=1) (by omega)
    norm_num [polyJet,d,a,b,q,r,mu] at H G
    constructor <;> linarith
  · have h2 : 2≤k := by omega
    have H := upper_step (polyJet A B C) hk
    have G := lower_step (polyJet A B C) hk
    rw [poly_high A B C (j:=2*k-1) (by omega),poly_high A B C (j:=2*k-1) (by omega),
      poly_high A B C (j:=2*k) (by omega),poly_high A B C (j:=2*(k+1)-1) (by omega),
      poly_high A B C (j:=2*(k+1)-1) (by omega)] at H
    rw [poly_high A B C (j:=2*k) (by omega),poly_high A B C (j:=2*k) (by omega),
      poly_high A B C (j:=2*(k+1)) (by omega)] at G
    simp at H G
    exact ⟨(sub_eq_zero.mp H).symm,sub_eq_zero.mp G⟩

theorem poly_nested (A B C : ℝ) : Nested (polyJet A B C) := by
  intro k hk
  obtain ⟨hU,hL⟩ := poly_steps A B C hk
  exact ⟨hL.ge,hU.le⟩

theorem poly_integral (A B C : ℝ) :
    (∫ t in (0:ℝ)..1, polyJet A B C 0 t)=A+B/2+C/3 := by
  let P : ℝ→ℝ := fun t ↦ A*t+B/2*t^2+C/3*t^3
  have hD (x : ℝ) : HasDerivAt P (polyJet A B C 0 x) x := by
    have H := (((hasDerivAt_id x).const_mul A).add (((hasDerivAt_id x).pow 2).const_mul (B/2))).add
      (((hasDerivAt_id x).pow 3).const_mul (C/3))
    change HasDerivAt P (A*1+(B/2)*((2:ℝ)*x^(2-1)*1)+(C/3)*((3:ℝ)*x^(3-1)*1)) x at H
    have he : A*1+(B/2)*((2:ℝ)*x^(2-1)*1)+(C/3)*((3:ℝ)*x^(3-1)*1)=polyJet A B C 0 x := by simp [polyJet] <;> ring
    rwa [he] at H
  have hi : IntervalIntegrable (polyJet A B C 0) volume 0 1 := by
    apply Continuous.intervalIntegrable; change Continuous (fun t : ℝ ↦ A+B*t+C*t^2); fun_prop
  rw [integral_eq_sub_of_hasDerivAt_of_le (by norm_num) (fun x _ ↦ (hD x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hD x) hi]
  dsimp [P]; ring

theorem poly_exact (A B C : ℝ) {k : ℕ} (hk : 1≤k) :
    U (polyJet A B C) k=(∫ t in (0:ℝ)..1,polyJet A B C 0 t) ∧
    L (polyJet A B C) k=(∫ t in (0:ℝ)..1,polyJet A B C 0 t) := by
  rw [poly_integral]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k; norm_num [U,L,polyJet,d,a,b,q,r,mu]; constructor <;> ring
    · have hK : 1≤k := by omega
      have H := ih hK
      have G := poly_steps A B C hK
      exact ⟨G.1.trans H.1,G.2.trans H.2⟩

end FromHH
