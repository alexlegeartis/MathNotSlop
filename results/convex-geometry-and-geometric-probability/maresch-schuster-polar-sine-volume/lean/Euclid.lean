import Cross
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
open scoped BigOperators RealInnerProductSpace
namespace MS
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def dotBilin (n : ℕ) : Bilin (E n) where
  map := LinearMap.mk₂ ℝ (inner ℝ) (fun x y z=>inner_add_left x y z)
    (fun c x y=>real_inner_smul_left x y c) (fun x y z=>inner_add_right x y z) (fun c x y=>real_inner_smul_right x y c)
  bound x y := abs_real_inner_le_norm x y
@[simp] lemma dotBilin_apply (n : ℕ) (x y : E n) : (dotBilin n).map x y=inner ℝ x y := rfl

def FiniteIso {S : Type} [Fintype S] {n : ℕ} (w : S→ℝ) (u : S→E n) : Prop :=
    ∀ x : E n, ∑ s,w s*(inner ℝ x (u s))^2=‖x‖^2
lemma iso_mass {S : Type} [Fintype S] {n : ℕ} {w : S→ℝ} {u : S→E n}
    (hu : ∀ s,‖u s‖=1) (hi : FiniteIso w u) : ∑ s,w s=(n:ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ∑ s,w s = ∑ s,w s*(∑ i, (inner ℝ (b i) (u s))^2) := by
      apply Finset.sum_congr rfl; intro s hs
      rw [b.sum_sq_inner_right,hu s,one_pow,mul_one]
    _ = ∑ i,∑ s,w s*(inner ℝ (b i) (u s))^2 := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = n := by unfold FiniteIso at hi; simp_rw [hi,b.norm_eq_one,one_pow]; simp
lemma iso_quad {S : Type} [Fintype S] {n : ℕ} {w : S→ℝ} {u : S→E n}
    (hi : FiniteIso w u) (f : E n→ₗ[ℝ] ℝ) (hf : ∀ x,|f x|≤‖x‖) :
    ∑ s,w s*(f (u s))^2≤1 := by
  let L : E n→L[ℝ] ℝ := f.mkContinuous 1 fun x=>by simpa [Real.norm_eq_abs] using hf x
  let z := (InnerProductSpace.toDual ℝ (E n)).symm L
  have hz (y : E n) : inner ℝ z y=f y := InnerProductSpace.toDual_symm_apply
  have he := hf z
  rw [←hz,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at he
  have hz1 : ‖z‖≤1 := by nlinarith [norm_nonneg z]
  simp_rw [←hz]
  rw [hi z]
  nlinarith [norm_nonneg z]

def isoFrame {S : Type} [Fintype S] {n : ℕ} (w : S→ℝ) (u : S→E n)
    (hw : ∀ s,0≤w s) (hu : ∀ s,‖u s‖=1) (hi : FiniteIso w u) : Frame S (E n) :=
    ⟨w,u,n,hw,hu,iso_mass hu hi,iso_quad hi⟩

def basisFrame {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) : Frame (Fin n) (E n) :=
  isoFrame (fun _=>1) b (fun _=>by norm_num) b.norm_eq_one (by intro x; simpa using b.sum_sq_inner_left x)
@[simp] lemma basis_weight {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n) : (basisFrame b).w s=1 := rfl
@[simp] lemma basis_u {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n) : (basisFrame b).u s=b s := rfl
lemma basis_dot {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (s t : Fin n) :
    (dotBilin n).map ((basisFrame b).u s) ((basisFrame b).u t)=if s=t then 1 else 0 := by
  rw [dotBilin_apply,basis_u,basis_u]
  by_cases h : s=t
  · subst t; simp [real_inner_self_eq_norm_sq,b.norm_eq_one]
  · simp [h,b.orthonormal.inner_eq_zero h]

theorem dot_graph_compare (prior : SpanningInput) {n : ℕ} {S : Type} [Fintype S]
    (w : S→ℝ) (u : S→E n) (hw : ∀ s,0≤w s) (hu : ∀ s,‖u s‖=1) (hi : FiniteIso w u)
    (b : OrthonormalBasis (Fin n) ℝ (E n)) (G : MultiGraph) (he : G.EvenCut) (a : ℕ→S) (c : ℕ→Fin n) :
    |integrate w G.vertices.toList (baseProd (isoFrame w u hw hu hi) G (fun _=>dotBilin n)) a| ≤
      integrate (fun _=>1) G.vertices.toList (baseProd (basisFrame b) G (fun _=>dotBilin n)) c :=
  graph_compare (isoFrame w u hw hu hi) (basisFrame b) (fun _=>dotBilin n) prior rfl (basis_weight b)
    (fun _=>basis_dot b) G he a c

end
end MS
