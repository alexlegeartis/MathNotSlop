import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic
namespace CubeFacet

abbrev V := Fin 4 → ℝ
def Eval (a x : V) : ℝ := ∑ j, a j*x j
def Poly {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) : Set V :=
  {x | ∀ i, Eval (A i) x ≤ b i}
def Vertex {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) (x : V) : Prop :=
  x ∈ Poly A b ∧ ∀ u v : V, u∈Poly A b → v∈Poly A b → x = (1/2:ℝ) • (u+v) → u=v

def FaceAt {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) (i : Fin m) : Set V :=
  {x | x∈Poly A b ∧ Eval (A i) x=b i}

noncomputable def active {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) (x : V) : Finset (Fin m) :=
  Finset.univ.filter fun i => Eval (A i) x=b i

@[simp] lemma mem_active {m : ℕ} {A : Fin m → V} {b : Fin m → ℝ} {x : V} {i : Fin m} :
    i∈active A b x ↔ Eval (A i) x=b i := by
  classical
  simp [active]

def Bounded {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) : Prop :=
  ∃ M : ℝ, 0≤M ∧ ∀ x∈Poly A b, ∀ j, |x j|≤M
def StrictInterior {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) : Prop :=
  ∃ x : V, ∀ i, Eval (A i) x < b i
def FacetWitness {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) : Prop :=
  ∀ i, ∃ x : V, Eval (A i) x=b i ∧ ∀ j, j≠i → Eval (A j) x<b j
def Simple {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) : Prop :=
  ∀ x, Vertex A b x → (active A b x).card=4

lemma eval_add (a x y : V) : Eval a (x+y)=Eval a x+Eval a y := by
  unfold Eval
  simp [mul_add,Finset.sum_add_distrib]
lemma eval_smul (a x : V) (r : ℝ) : Eval a (r • x)=r*Eval a x := by
  unfold Eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp
  ring
lemma eval_zero (a : V) : Eval a 0=0 := by simp [Eval]
lemma eval_sub (a x y : V) : Eval a (x-y)=Eval a x-Eval a y := by
  unfold Eval
  simp [mul_sub,Finset.sum_sub_distrib]

lemma poly_convex {m : ℕ} (A : Fin m → V) (b : Fin m → ℝ) :
    Convex ℝ (Poly A b) := by
  intro x hx y hy s t hs ht hst
  intro i
  rw [eval_add,eval_smul,eval_smul]
  calc s*Eval (A i) x+t*Eval (A i) y ≤ s*b i+t*b i :=
    add_le_add (mul_le_mul_of_nonneg_left (hx i) hs) (mul_le_mul_of_nonneg_left (hy i) ht)
  _ = (s+t)*b i := by ring
  _ = b i := by rw [hst,one_mul]

lemma midpoint_active {m : ℕ} {A : Fin m → V} {b : Fin m → ℝ} {x u v : V}
    (hu : u∈Poly A b) (hv : v∈Poly A b) (hx : x=(1/2:ℝ) • (u+v))
    {i : Fin m} (hi : Eval (A i) x=b i) :
    Eval (A i) u=b i ∧ Eval (A i) v=b i := by
  rw [hx,eval_smul,eval_add] at hi
  exact ⟨by linarith [hu i,hv i],by linarith [hu i,hv i]⟩

lemma vertex_of_active_unique {m : ℕ} {A : Fin m → V} {b : Fin m → ℝ} {x : V}
    (hx : x∈Poly A b)
    (H : ∀ p∈Poly A b, (∀ i, Eval (A i) x=b i → Eval (A i) p=b i) → p=x) :
    Vertex A b x := by
  refine ⟨hx,?_⟩
  intro u v hu hv hmid
  have hu' := H u hu (fun i hi => (midpoint_active hu hv hmid hi).1)
  have hv' := H v hv (fun i hi => (midpoint_active hu hv hmid hi).2)
  exact hu'.trans hv'.symm

lemma vertex_convex_comb {m : ℕ} {A : Fin m → V} {b : Fin m → ℝ} {x u v : V}
    (hx : Vertex A b x) (hu : u∈Poly A b) (hv : v∈Poly A b)
    {s : ℝ} (hs : 0<s) (ht : s<1)
    (hmid : x=s • u+(1-s) • v) : u=v := by
  let d := min s (1-s)
  have hd : 0<d := by dsimp [d]; exact lt_min hs (by linarith)
  have hds : d≤s := min_le_left _ _
  have hdt : d≤1-s := min_le_right _ _
  let p := (s+d) • u+(1-s-d) • v
  let q := (s-d) • u+(1-s+d) • v
  have hp : p∈Poly A b := poly_convex A b hu hv (by linarith) (by linarith) (by ring)
  have hq : q∈Poly A b := poly_convex A b hu hv (by linarith) (by linarith) (by ring)
  have he : x=(1/2:ℝ) • (p+q) := by
    rw [hmid]
    funext j
    simp [p,q]
    ring
  have hpq := hx.2 p q hp hq he
  funext j
  have hh := congrFun hpq j
  simp [p,q] at hh
  have hz : 2*d*(u j-v j)=0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

end CubeFacet
