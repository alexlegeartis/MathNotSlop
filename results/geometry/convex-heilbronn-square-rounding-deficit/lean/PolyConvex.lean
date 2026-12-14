import GridSupport
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Basic

namespace OSP.HeilbronnRounding
open scoped BigOperators

def crossLinear (u : ℝ×ℝ) : (ℝ×ℝ) →ₗ[ℝ] ℝ where
  toFun := cross u
  map_add' x y := by unfold cross; simp; ring
  map_smul' c x := by
    change cross u (c • x) = c * cross u x
    unfold cross
    simp
    ring

theorem cross_difference (a x y : ℝ×ℝ) :
    cross a (difference x y) = cross a x-cross a y := by
  unfold cross difference
  simp
  ring

def StrictPosition {ι : Type*} (v : ι→ℝ×ℝ) : Prop :=
  ∀ (s : Set ι) (i : ι), v i ∈ convexHull ℝ (v '' s) → i ∈ s

theorem finite_exposed_convex {ι : Type*} (v : ι→ℝ×ℝ)
    (h : ∀ i,∃ f : (ℝ×ℝ) →ₗ[ℝ] ℝ, ∀ j, j≠i→f (v i)<f (v j)) :
    StrictPosition v := by
  intro S i H
  by_contra hi
  obtain ⟨f,hf⟩ := h i
  let T := f ⁻¹' Set.Ioi (f (v i))
  have hT : Convex ℝ T := (convex_Ioi _).linear_preimage f
  have hsub : v '' S ⊆ T := by
    rintro _ ⟨j,hj,rfl⟩
    exact hf j (fun h=>hi (h ▸ hj))
  have K := convexHull_min hsub hT H
  exact (lt_irrefl (f (v i))) K

theorem edge_support_exposed {n : ℕ} [NeZero n] (hn : 16≤n)
    (L : Fin n→ℝ) (hL : ∀i,0<L i)
    (hx : ∑ i,L i*(gridDir n i).1=0) (hy : ∑ i,L i*(gridDir n i).2=0) :
    let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
    (∀ i j, j≠i → j≠i+1 → 0<cross (e i) (difference (gridVertex n e j) (gridVertex n e i))) ∧
    (∀ i,∃ f : (ℝ×ℝ) →ₗ[ℝ] ℝ, ∀ j, j≠i→f (gridVertex n e i)<f (gridVertex n e j)) := by
  let e : Fin n→ℝ×ℝ := fun i=>(L i*(gridDir n i).1,L i*(gridDir n i).2)
  let v := gridVertex n e
  let C : Fin n→Fin n→ℝ := fun i j => cross (e i) (difference (v j) (v i))
  have C0 (i : Fin n) : C i i=0 := by simp [C,difference,cross]
  have C1 (i : Fin n) : C i (i+1)=0 := by
    change cross (e i) (difference (gridVertex n e (i+1)) (gridVertex n e i))=0
    rw [vertex_edge (by omega) e hx hy i]
    simp [cross]; ring
  have HC (i j : Fin n) (hji : j≠i) (hj1 : j≠i+1) : 0<C i j := by
    let k := j-i
    have hk : i+k=j := by dsimp [k]; abel
    have K : 1<k.val := by
      by_contra! J
      by_cases hZ : k.val=0
      · have E : k=0 := Fin.ext hZ
        rw [E,add_zero] at hk
        exact hji hk.symm
      · have E : k=1 := Fin.ext (by
          have hn1 : 1<n := by omega
          simpa [Fin.val_one, Nat.mod_eq_of_lt hn1] using (show k.val=1 by omega))
        rw [E] at hk
        exact hj1 hk.symm
    have H := grid_strict_edge_support hn L hL hx hy i k K
    change 0<C i (i+k) at H
    rwa [hk] at H
  have HC0 (i j : Fin n) : 0≤C i j := by
    by_cases H : j=i
    · rw [H,C0]
    by_cases J : j=i+1
    · rw [J,C1]
    · exact (HC i j H J).le
  refine ⟨HC,?_⟩
  change ∀ i, ∃ f : (ℝ×ℝ) →ₗ[ℝ] ℝ, ∀ j, j≠i→f (v i)<f (v j)
  intro i
  let f := crossLinear (e (i-1)) + crossLinear (e i)
  refine ⟨f,?_⟩
  intro j hj
  have hp : i-1+1=i := sub_add_cancel _ _
  have H₁ : 0≤C (i-1) j := HC0 _ _
  have H₂ : 0≤C i j := HC0 _ _
  have P₁ : C (i-1) i=0 := by simpa only [hp] using C1 (i-1)
  have P₂ := C0 i
  have push : 0<C (i-1) j+C i j := by
    by_cases H : j=i+1
    · have hjp : j≠i-1 := by
        intro E
        have R : ((2:ℕ):ℕ)<n := by omega
        have J : (2:Fin n)=0 := by
          rw [H] at E
          have P := congrArg (fun x : Fin n=>x+1) E
          change i+1+1=i-1+1 at P
          rw [hp,add_assoc,show (1:Fin n)+1=2 by apply Fin.ext; simp [Fin.add_def,Nat.mod_eq_of_lt (show 1<n by omega)]] at P
          exact add_left_cancel (show i+2=i+0 by simpa only [add_zero] using P)
        have U := congrArg Fin.val J
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt R] using U
      have J : j≠i-1+1 := hp.symm ▸ hj
      exact add_pos_of_pos_of_nonneg (HC _ _ hjp J) H₂
    · exact add_pos_of_nonneg_of_pos H₁ (HC _ _ hj H)
  dsimp [C] at push P₁ P₂
  simp only [cross_difference] at push
  simp only [cross_difference] at P₁ P₂
  change cross (e (i-1)) (v i)+cross (e i) (v i) <
    cross (e (i-1)) (v j)+cross (e i) (v j)
  linarith only [push,P₁]

theorem scaled_exposed {ι : Type*} (v : ι→ℝ×ℝ) (B a b : ℝ) (hB : 0<B)
    (hv : ∀ i,∃ f : (ℝ×ℝ) →ₗ[ℝ] ℝ, ∀ j, j≠i→f (v i)<f (v j)) :
    StrictPosition (fun i=>scaleVert B a b (v i)) := by
  apply finite_exposed_convex
  intro i
  obtain ⟨f,hf⟩ := hv i
  refine ⟨f, fun j hj => ?_⟩
  have E (x : ℝ×ℝ) : scaleVert B a b x = B⁻¹ • x + (a,b) := by
    apply Prod.ext <;> simp [scaleVert,div_eq_mul_inv,mul_comm]
  simp only [E,map_add,map_smul,smul_eq_mul,add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left (hf j hj) (inv_pos.mpr hB)

#print axioms edge_support_exposed
#print axioms scaled_exposed
end OSP.HeilbronnRounding
