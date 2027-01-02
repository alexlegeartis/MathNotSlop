import Sampler
import Exit
import Hull
namespace BrownVertex
open Set MeasureTheory Finset
def four : Family 4 := univ.powersetCard 2
def pairs : Fin 6 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
lemma pairs_ok : ∀ i, pairs i ∈ four := by decide
lemma pairs_inj : Function.Injective pairs := by
  intro a b h
  exact (show ∀ x y, pairs x=pairs y → x=y by decide) a b h
lemma four_image : Finset.univ.image pairs = four := by decide
lemma sum_pairs (f : Finset (Fin 4) → ℝ) :
    (∑ j, f (pairs j)) = ∑ T ∈ four, f T := by
  rw [← four_image,Finset.sum_image (fun _ _ _ _ h => pairs_inj h)]
lemma four_poly (z : Fin 4 → ℝ) : z ∈ poly four ↔ hyp z :=
  (hyp_hull z).symm
lemma chart_meas : Measurable chart := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [chart,U,V,A,B,rr,xx,yy] <;> fun_prop
lemma chart_affine : affineChart chart := by
  constructor
  · exact chart_isometry
  · intro p q a
    funext i; fin_cases i <;> simp [chart,rr,xx,yy,U,V,A,B,Pi.smul_apply,smul_eq_mul] <;> ring
lemma chart_covers : poly four ⊆ Set.range chart :=
  fun z hz => ⟨invChart z, chart_right ((four_poly z).1 hz)⟩
variable {Ω : Type*} [MeasurableSpace Ω] (G : AmbientBM 4 Ω)
variable (S : SamplerFacts G)
noncomputable def w4 (p : Pt) (i : Fin 6) : ℝ := mass G four (chart p) (pairs i)
include S in
lemma norm4 (p : Pt) (hp : hyp (chart p)) : ∑ i, w4 G p i = 1 := by
  have E := S.norm four (chart p) ((four_poly _).2 hp)
  exact (sum_pairs _).trans E
include S in
lemma marg4 (p : Pt) (hp : hyp (chart p)) (i : Fin 4) :
    ∑ j : Fin 6, (if i ∈ pairs j then w4 G p j else 0) = chart p i := by
  have E := S.marg four (chart p) ((four_poly _).2 hp) i
  exact (sum_pairs _).trans E
def px : Fin 4 → Fin 4 := ![1,0,2,3]
def py : Fin 4 → Fin 4 := ![0,1,3,2]
lemma px_inj : Function.Injective px := by
  intro a b h
  exact (show ∀ x y, px x=px y → x=y by decide) a b h
lemma py_inj : Function.Injective py := by
  intro a b h
  exact (show ∀ x y, py x=py y → x=y by decide) a b h
lemma px_ok : relabel px four = four := by decide
lemma py_ok : relabel py four = four := by decide
lemma px_chart (p : Pt) : chart (negX p) ∘ px = chart p := by
  funext i; fin_cases i <;> simp [chart,U,V,A,B,rr,xx,yy,px,negX] <;> ring
lemma py_chart (p : Pt) : chart (negY p) ∘ py = chart p := by
  funext i; fin_cases i <;> simp [chart,U,V,A,B,rr,xx,yy,py,negY] <;> ring
lemma px_pairs : (pairs 1).image px = pairs 3 := by decide
lemma py_pairs : (pairs 4).image py = pairs 3 := by decide
noncomputable def law4 : Law where
  w := w4 G
  meas i := (S.measurable_mass four (pairs i)).comp chart_meas
  nonneg p _ i := mass_nonneg G four (chart p) (pairs i)
  norm := norm4 G S
  m1 p hp := by
    have H := marg4 G S p hp 0
    simpa [Fin.sum_univ_succ,pairs,chart,Fin.ext_iff,add_assoc] using H
  m2 p hp := by
    have H := marg4 G S p hp 1
    simpa [Fin.sum_univ_succ,pairs,chart,Fin.ext_iff,add_assoc] using H
  m3 p hp := by
    have H := marg4 G S p hp 2
    simpa [Fin.sum_univ_succ,pairs,chart,Fin.ext_iff,add_assoc] using H
  m4 p hp := by
    have H := marg4 G S p hp 3
    simpa [Fin.sum_univ_succ,pairs,chart,Fin.ext_iff,add_assoc] using H
  swapX p hp := by
    have H := S.equiv four px px_inj px_ok (chart p) ((four_poly _).2 hp)
      (chart (negX p)) (px_chart p) (pairs 1) (pairs_ok 1)
    rw [px_pairs] at H
    exact H
  swapY p hp := by
    have H := S.equiv four py py_inj py_ok (chart p) ((four_poly _).2 hp)
      (chart (negY p)) (py_chart p) (pairs 4) (pairs_ok 4)
    rw [py_pairs] at H
    exact H
variable {Ω' : Type*} [MeasurableSpace Ω'] {M : BrownianFamily Ω'}
include S in
lemma restart4 (R : ChartRestart G M) : Restart (M:=M) (law4 G S) := by
  intro p D hD kD hp _ hcl i
  exact R four chart chart_affine chart_covers p D hD kD hp
    (fun z hz => (four_poly _).2 (hcl z hz)) (pairs i) (pairs_ok i)
end BrownVertex
