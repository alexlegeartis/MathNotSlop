import RadiusLower
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
open scoped BigOperators Matrix RealInnerProductSpace
namespace LocalRenyi
variable {n : Type*} [Fintype n]

abbrev HS (n : Type*) := EuclideanSpace ℂ (n × n)
noncomputable local instance : InnerProductSpace ℝ (HS n) := InnerProductSpace.complexToReal

def asMat (x : HS n) : Matrix n n ℂ := fun i j => x (i,j)
def fromMat (A : Matrix n n ℂ) : HS n := WithLp.toLp 2 (fun p => A p.1 p.2)

@[simp] theorem asMat_fromMat (A : Matrix n n ℂ) : asMat (fromMat A)=A := by
  ext i j
  rfl

@[simp] theorem fromMat_asMat (x : HS n) : fromMat (asMat x)=x := by
  apply WithLp.ofLp_injective
  funext p
  cases p
  rfl

noncomputable def hsL (A : Matrix n n ℂ) : HS n →ₗ[ℝ] HS n where
  toFun x := fromMat (A * asMat x)
  map_add' x y := by
    change fromMat (A * (asMat x + asMat y)) = _
    rw [mul_add]
    rfl
  map_smul' r x := by
    change fromMat (A * (r • asMat x)) = _
    rw [Matrix.mul_smul]
    rfl

noncomputable def hsR (A : Matrix n n ℂ) : HS n →ₗ[ℝ] HS n where
  toFun x := fromMat (asMat x * A)
  map_add' x y := by
    change fromMat ((asMat x + asMat y) * A) = _
    rw [add_mul]
    rfl
  map_smul' r x := by
    change fromMat ((r • asMat x) * A) = _
    rw [Matrix.smul_mul]
    rfl

@[simp] theorem asMat_hsL (A : Matrix n n ℂ) (x : HS n) :
    asMat (hsL A x) = A * asMat x := asMat_fromMat _
@[simp] theorem asMat_hsR (A : Matrix n n ℂ) (x : HS n) :
    asMat (hsR A x) = asMat x * A := asMat_fromMat _

theorem hs_inner (x y : HS n) :
    ⟪x,y⟫ = (Matrix.trace ((asMat x)ᴴ * asMat y)).re := by
  change (inner ℂ x y).re = _
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.inner_apply', asMat]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem hsL_symm (A : Matrix n n ℂ) (hA : Aᴴ=A) : Symm (hsL A) := by
  intro x y
  simp only [hs_inner, asMat_hsL, Matrix.conjTranspose_mul, hA, mul_assoc]

theorem hsR_symm (A : Matrix n n ℂ) (hA : Aᴴ=A) : Symm (hsR A) := by
  intro x y
  simp only [hs_inner, asMat_hsR, Matrix.conjTranspose_mul, hA, ←mul_assoc]
  rw [mul_assoc A, Matrix.trace_mul_comm A]

theorem hs_comm (A B : Matrix n n ℂ) (x : HS n) :
    hsL A (hsR B x)=hsR B (hsL A x) := by
  rw [← fromMat_asMat (hsL A (hsR B x)),← fromMat_asMat (hsR B (hsL A x))]
  simp only [asMat_hsL,asMat_hsR,mul_assoc]

theorem hsL_idem (A : Matrix n n ℂ) (hA : A*A=A) (x : HS n) :
    hsL A (hsL A x)=hsL A x := by
  rw [← fromMat_asMat (hsL A (hsL A x)),← fromMat_asMat (hsL A x)]
  simp only [asMat_hsL,asMat_fromMat, ←mul_assoc,hA]

theorem hsR_idem (A : Matrix n n ℂ) (hA : A*A=A) (x : HS n) :
    hsR A (hsR A x)=hsR A x := by
  rw [← fromMat_asMat (hsR A (hsR A x)),← fromMat_asMat (hsR A x)]
  simp only [asMat_hsR,asMat_fromMat,mul_assoc,hA]

#print axioms hsL_symm
#print axioms hsR_symm
#print axioms hs_comm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def hsNorm (A : Matrix n n ℂ) : ℝ := ‖fromMat A‖

theorem hsL_zero (A B : Matrix n n ℂ) (h : A*B=0) (x : HS n) :
    hsL A (hsL B x)=0 := by
  change fromMat (A * asMat (fromMat (B * asMat x))) = _
  rw [asMat_fromMat, ←mul_assoc,h,zero_mul]
  rfl

theorem hsR_zero (A B : Matrix n n ℂ) (h : B*A=0) (x : HS n) :
    hsR A (hsR B x)=0 := by
  change fromMat (asMat (fromMat (asMat x * B)) * A) = _
  rw [asMat_fromMat,mul_assoc,h,mul_zero]
  rfl

theorem matrix_overlap_bound {κ : ι → Type*} [∀ i,Fintype (κ i)]
    (a : ι → ℝ) (ha : ∀ i, 0≤a i) (hA : 0<∑ i,a i)
    (P : ι → Matrix n n ℂ) (ps : ∀ i,(P i)ᴴ=P i) (pid : ∀ i,P i * P i = P i)
    (adj : ι → Finset ι) (notSelf : ∀ i,i∉adj i)
    (orth : ∀ i j, i≠j → j∉adj i → P j*P i=0)
    (width : ι → ℝ) (hw : ∀ i,0≤width i)
    (classes : (i : ι) → κ i → Finset ι) (subN : ∀ i k,classes i k⊆adj i)
    (colors : ∀ i k, ∀ j∈classes i k, ∀ j'∈classes i k, j≠j' → j'∉adj j)
    (multiplicity : ∀ i j,j∈adj i →
       a j=width i*(∑ k, if j∈classes i k then (1:ℝ) else 0))
    (budget : ∀ i,a i+width i*Fintype.card (κ i)≤1)
    (X : Matrix n n ℂ) (Y : ι→Matrix n n ℂ)
    (hX : hsNorm X=1) (hY : ∀ i,hsNorm (Y i)=1)
    (hYL : ∀ i,P i * Y i=Y i) (hYR : ∀ i,Y i*P i=Y i) :
    ∃ i, 0<a i ∧ (Matrix.trace ((Y i)ᴴ * X)).re≤1/Real.sqrt (∑ i,a i) := by
  let L := fun i => hsL (P i)
  let R := fun i => hsR (P i)
  have SL : ∀ i, Symm (L i) := fun i => hsL_symm _ (ps i)
  have SR : ∀ i, Symm (R i) := fun i => hsR_symm _ (ps i)
  have IL : ∀ i x,L i (L i x)=L i x := fun i=> hsL_idem _ (pid i)
  have IR : ∀ i x,R i (R i x)=R i x := fun i=> hsR_idem _ (pid i)
  have CLa (i j : ι) (h : i≠j) (hz : j∉adj i) (x : HS n) :
      L j (L i x)=0 := hsL_zero _ _ (orth i j h hz) x
  have CRa (i j : ι) (h : i≠j) (hz : j∉adj i) (x : HS n) :
      R j (R i x)=0 := by
    have Z := congrArg Matrix.conjTranspose (orth i j h hz)
    simp only [Matrix.conjTranspose_mul, ps, Matrix.conjTranspose_zero] at Z
    exact hsR_zero _ _ Z x
  have ZL (i : ι) (y : HS n) (hy : L i y=y) := neighbor_charge L SL IL a i
    (adj i) (width i) (hw i) (classes i) (notSelf i) (subN i)
    (fun k j hj j' hj' h => CLa j' j h.symm (colors i k j' hj' j hj h.symm))
    (fun j h hz => CLa i j h.symm hz) (multiplicity i) (budget i) y hy
  have ZR (i : ι) (y : HS n) (hy : R i y=y) := neighbor_charge R SR IR a i
    (adj i) (width i) (hw i) (classes i) (notSelf i) (subN i)
    (fun k j hj j' hj' h => CRa j' j h.symm (colors i k j' hj' j hj h.symm))
    (fun j h hz => CRa i j h.symm hz) (multiplicity i) (budget i) y hy
  have FL (i : ι) : L i (fromMat (Y i))=fromMat (Y i) := by
    change fromMat (P i * asMat (fromMat (Y i))) = _
    rw [asMat_fromMat,hYL]
  have FR (i : ι) : R i (fromMat (Y i))=fromMat (Y i) := by
    change fromMat (asMat (fromMat (Y i)) * P i) = _
    rw [asMat_fromMat,hYR]
  obtain ⟨i,hi,h⟩ := overlap_bound a ha hA L R SL SR IL IR
    (fun i j => hs_comm (P j) (P i)) ZL ZR (fromMat X) (fun i=>fromMat (Y i)) hX hY FL FR
  exact ⟨i,hi,by simpa only [hs_inner,asMat_fromMat] using h⟩

#print axioms matrix_overlap_bound
theorem matrix_projection_bound {κ : ι → Type*} [∀ i,Fintype (κ i)]
    (a : ι → ℝ) (ha : ∀ i, 0≤a i) (hA : 0<∑ i,a i)
    (P : ι → Matrix n n ℂ) (ps : ∀ i,(P i)ᴴ=P i) (pid : ∀ i,P i * P i = P i)
    (adj : ι → Finset ι) (notSelf : ∀ i,i∉adj i)
    (orth : ∀ i j, i≠j → j∉adj i → P j*P i=0)
    (width : ι → ℝ) (hw : ∀ i,0≤width i)
    (classes : (i : ι) → κ i → Finset ι) (subN : ∀ i k,classes i k⊆adj i)
    (colors : ∀ i k, ∀ j∈classes i k, ∀ j'∈classes i k, j≠j' → j'∉adj j)
    (multiplicity : ∀ i j,j∈adj i →
       a j=width i*(∑ k, if j∈classes i k then (1:ℝ) else 0))
    (budget : ∀ i,a i+width i*Fintype.card (κ i)≤1)
    (X : Matrix n n ℂ) (hX : hsNorm X=1) :
    ∃ i, 0<a i ∧ hsNorm (P i * X * P i)^2≤1/(∑ i,a i) := by
  let L := fun i => hsL (P i)
  let R := fun i => hsR (P i)
  have SL : ∀ i, Symm (L i) := fun i => hsL_symm _ (ps i)
  have SR : ∀ i, Symm (R i) := fun i => hsR_symm _ (ps i)
  have IL : ∀ i x,L i (L i x)=L i x := fun i=> hsL_idem _ (pid i)
  have IR : ∀ i x,R i (R i x)=R i x := fun i=> hsR_idem _ (pid i)
  have CLa (i j : ι) (h : i≠j) (hz : j∉adj i) (x : HS n) :
      L j (L i x)=0 := hsL_zero _ _ (orth i j h hz) x
  have CRa (i j : ι) (h : i≠j) (hz : j∉adj i) (x : HS n) :
      R j (R i x)=0 := by
    have Z := congrArg Matrix.conjTranspose (orth i j h hz)
    simp only [Matrix.conjTranspose_mul, ps, Matrix.conjTranspose_zero] at Z
    exact hsR_zero _ _ Z x
  have ZL (i : ι) (y : HS n) (hy : L i y=y) := neighbor_charge L SL IL a i
    (adj i) (width i) (hw i) (classes i) (notSelf i) (subN i)
    (fun k j hj j' hj' h => CLa j' j h.symm (colors i k j' hj' j hj h.symm))
    (fun j h hz => CLa i j h.symm hz) (multiplicity i) (budget i) y hy
  have ZR (i : ι) (y : HS n) (hy : R i y=y) := neighbor_charge R SR IR a i
    (adj i) (width i) (hw i) (classes i) (notSelf i) (subN i)
    (fun k j hj j' hj' h => CRa j' j h.symm (colors i k j' hj' j hj h.symm))
    (fun j h hz => CRa i j h.symm hz) (multiplicity i) (budget i) y hy

  have B := frame_bound a ha L R SL SR IL IR (fun i j => hs_comm (P j) (P i))
    ZL ZR (fromMat X)
  change (∑ i,a i * ‖L i (R i (fromMat X))‖^2) ≤ hsNorm X^2 at B
  rw [hX,one_pow] at B
  have LR (i : ι) : ‖L i (R i (fromMat X))‖ = hsNorm (P i * X * P i) := by
    change ‖fromMat (P i * asMat (fromMat (asMat (fromMat X) * P i)))‖ = _
    simp only [asMat_fromMat, hsNorm, mul_assoc]
  simp only [LR] at B
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i,0<a i := by
    by_contra! H
    exact hA.not_ge (Finset.sum_nonpos (fun j _=>H j))
  have Z (j : ι) : a j*(1/(∑ i,a i)) ≤ a j*hsNorm (P j*X*P j)^2 := by
    rcases (ha j).eq_or_lt with h₀|hj
    · simp [←h₀]
    · exact mul_le_mul_of_nonneg_left (h j hj).le (ha j)
  have Q := Finset.sum_lt_sum (fun j _=>Z j)
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i hi) hi⟩
  rw [←Finset.sum_mul] at Q
  have H : (∑ i,a i)*(1/(∑ i,a i))=1 := by field_simp
  rw [H] at Q
  exact (not_lt_of_ge B) Q

#print axioms matrix_projection_bound
end LocalRenyi
