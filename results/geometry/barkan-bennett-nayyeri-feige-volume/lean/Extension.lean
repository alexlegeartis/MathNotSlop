import Supremum
namespace BBN
open Set

noncomputable def L (d : Nat) : ℝ := Real.sqrt (2*(d:ℝ)/(d+1:ℝ))

theorem L_sq (d : Nat) (hd : 0<d) : L d^2=2*(d:ℝ)/(d+1:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem L_ge_one (d : Nat) (hd : 0<d) : 1≤L d := by
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hs := L_sq d hd
  have h : (1:ℝ)≤2*(d:ℝ)/(d+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hl : 0≤L d := Real.sqrt_nonneg _
  exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) hl).mp (by rw [hs]; norm_num; exact h)

-- Exact finite-family statement of Grünbaum 1959, pp.487,493, Definition 1 and Theorem 3.
-- Pairwise intersecting balls in R^d admit a common point after multiplying each radius by L.
def GrunbaumPrior : Prop :=
  ∀ (d m : Nat), 0<d →
    ∀ (p : Fin m→ED d) (r : Fin m→ℝ),
    (∀ i, 0≤r i) →
    (∀ i j, dist (p i) (p j)≤r i+r j) →
    ∃ w : ED d, ∀ i, dist w (p i)≤L d*r i

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

theorem grunbaum_on_finite (G : GrunbaumPrior) (d : Nat) (hd : 0<d)
    [Fintype Y] (p : Y→ED d) (r : Y→ℝ)
    (hr : ∀ i,0≤r i) (hpair : ∀ i j,dist (p i) (p j)≤r i+r j) :
    ∃ w : ED d, ∀ i,dist w (p i)≤L d*r i := by
  let e := Fintype.equivFin Y
  obtain ⟨w,h⟩ := G d (Fintype.card Y) hd (p ∘ e.symm) (r ∘ e.symm)
    (fun i=>hr _) (fun i j=>hpair _ _)
  exact ⟨w,fun i=>by simpa [e] using h (e i)⟩

theorem one_point_extend_map (G : GrunbaumPrior) (d : Nat) (hd : 0<d)
    [Fintype Y] (e : Y→Z) (he : ∀ x y,dist (e x) (e y)=dist x y)
    (z : Z) (hz : z∉Set.range e) (hcover : ∀ x : Z, x=z ∨ x∈Set.range e)
    (f : Y→ED d) (hf : Contract f) :
    ∃ g : Z→ED d, Contract g ∧ ∀ y, g (e y)=(L d)⁻¹ • f y := by
  classical
  have hl : 0<L d := lt_of_lt_of_le zero_lt_one (L_ge_one d hd)
  have heinj : Function.Injective e := by
    intro x y heq
    apply dist_eq_zero.mp
    rw [←he x y,heq,dist_self]
  let r : Y→ℝ := fun y=>dist (e y) z
  have hp : ∀ x y,dist (f x) (f y)≤r x+r y := by
    intro x y
    calc
      _ ≤ dist x y := hf x y
      _ = dist (e x) (e y) := (he x y).symm
      _ ≤ dist (e x) z+dist z (e y) := dist_triangle _ _ _
      _ = r x+r y := by rw [dist_comm z]
  obtain ⟨w,hw⟩ := grunbaum_on_finite G d hd f r (fun _=>dist_nonneg) hp
  let g0 : Z→ED d := fun x=>if h : x∈Set.range e then f (Classical.choose h) else w
  have hE (y : Y) : g0 (e y)=f y := by
    unfold g0
    rw [dif_pos (Set.mem_range_self y)]
    congr 1
    exact heinj (Classical.choose_spec (Set.mem_range_self y))
  have hZ : g0 z=w := dif_neg hz
  have h0 (x y : Z) : dist (g0 x) (g0 y)≤L d*dist x y := by
    rcases hcover x with rfl | ⟨u,rfl⟩ <;> rcases hcover y with rfl | ⟨v,rfl⟩
    · simp
    · rw [hZ,hE]
      simpa [r,dist_comm] using hw v
    · rw [hZ,hE,dist_comm (f u) w]
      exact hw u
    · rw [hE,hE,he]
      exact (hf u v).trans (le_mul_of_one_le_left dist_nonneg (L_ge_one d hd))
  let g : Z→ED d := fun x=>(L d)⁻¹ • g0 x
  refine ⟨g,?_,fun y=>by simp [g,hE]⟩
  intro x y
  unfold g
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
  rw [←dist_eq_norm]
  calc
    _ ≤ (L d)⁻¹*(L d*dist x y) := mul_le_mul_of_nonneg_left (h0 x y) (by positivity)
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ (ne_of_gt hl),one_mul]

theorem one_point_comparison (G : GrunbaumPrior) (d : Nat) (hd : 0<d)
    [Fintype Y] (e : Y→Z) (he : ∀ x y,dist (e x) (e y)=dist x y)
    (z : Z) (hz : z∉Set.range e) (hcover : ∀ x : Z, x=z ∨ x∈Set.range e)
    (s : Fin (d+1)→Y) :
    AV d (e ∘ s)≤AV d s ∧ AV d s≤(L d)^d*AV d (e ∘ s) := by
  have hl : 0<L d := lt_of_lt_of_le zero_lt_one (L_ge_one d hd)
  refine ⟨AV_restrict d hd e (fun x y=>(he x y).le) s,?_⟩
  apply AV_le
  intro f hf
  obtain ⟨g,hg,hge⟩ := one_point_extend_map G d hd e he z hz hcover f hf
  have H := volume_le_AV d hd (e ∘ s) g hg
  have He : g ∘ (e ∘ s)=fun i=>(L d)⁻¹ • (f ∘ s) i := by funext i; exact hge (s i)
  rw [He,volume_smul _ _ (inv_nonneg.mpr hl.le),inv_pow] at H
  have hp : 0<(L d)^d := pow_pos hl _
  have H' := mul_le_mul_of_nonneg_left H hp.le
  rwa [←mul_assoc,mul_inv_cancel₀ (ne_of_gt hp),one_mul] at H'

#print axioms one_point_comparison
end BBN
