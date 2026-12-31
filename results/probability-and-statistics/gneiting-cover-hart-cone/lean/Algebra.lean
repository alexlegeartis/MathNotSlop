import FiniteModel
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

theorem mean_scale {X : Type*} [Fintype X] (L : Loss X) (c : ℝ) (p : X→ℝ) (i : X) :
    mean L (fun j=>c*p j) i=c*mean L p i := by
  rw [mean,mean,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj; ring

theorem quad_scale {X : Type*} [Fintype X] (L : Loss X) (c : ℝ) (p : X→ℝ) :
    quad L (fun j=>c*p j)=c^2*quad L p := by
  rw [quad,quad,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  rw [mean_scale]; ring

theorem sum_eq_zero_of_nonneg {X : Type*} [Fintype X] {p : X→ℝ}
    (hp : ∀j,0≤p j) (hs : ∑j,p j=0) : p=0 := by
  funext i
  have H := Finset.single_le_sum (f:=p) (fun j _=>hp j) (Finset.mem_univ i)
  rw [hs] at H
  exact le_antisymm H (hp i)

theorem CH_unnormalized {X : Type*} [Fintype X] {L : Loss X} (h : FiniteCH L)
    (w : X→ℝ) (hw : ∀i,0≤w i) (i : X) :
    quad L w≤2*(∑j,w j)*mean L w i := by
  let S := ∑j,w j
  have hS : 0≤S := Finset.sum_nonneg fun j _=>hw j
  by_cases hz : S=0
  · have H := sum_eq_zero_of_nonneg hw hz
    simp [H,quad,mean]
  · have hpos : 0<S := lt_of_le_of_ne hS (Ne.symm hz)
    let p : X→ℝ := fun j=>S⁻¹*w j
    have hp : ProbVec p := by
      refine ⟨fun j=>mul_nonneg (inv_nonneg.mpr hS) (hw j),?_⟩
      change ∑j,S⁻¹*w j=1
      rw [←Finset.mul_sum,show (∑j,w j)=S from rfl,inv_mul_cancel₀ hz]
    have he : (fun j=>S*p j)=w := by
      funext j; dsimp [p]; rw [←mul_assoc,mul_inv_cancel₀ hz,one_mul]
    change quad L w≤2*S*mean L w i
    have hq : quad L w=S^2*quad L p := by rw [←he,quad_scale]
    have hm : mean L w i=S*mean L p i := by rw [←he,mean_scale]
    rw [hq,hm]
    nlinarith only [mul_le_mul_of_nonneg_left (h.2.2 p hp i) (sq_nonneg S)]

def anchorQuad {X : Type*} [Fintype X] (L : Loss X) (a : X) (p : X→ℝ) : ℝ :=
  ∑i,∑j,p i*p j*(L a i+L a j-L i j)

theorem anchorQuad_eq {X : Type*} [Fintype X] (L : Loss X) (a : X) (p : X→ℝ) :
    anchorQuad L a p=2*(∑i,p i)*mean L p a-quad L p := by
  unfold anchorQuad quad mean
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h1 : (∑i,∑j,p i*p j*L a i)=(∑i,p i*L a i)*(∑j,p j) := by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj; ring
  have h2 : (∑i,∑j,p i*p j*L a j)=(∑i,p i)*(∑j,L a j*p j) := by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj; ring
  have h3 : (∑i,∑j,p i*p j*L i j)=(∑i,p i*(∑j,L i j*p j)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj; ring
  rw [h1,h2,h3]
  simp_rw [mul_comm (p _) (L a _)]
  ring

theorem copositive_iff {X : Type*} [Fintype X] {L : Loss X} :
    FiniteCH L↔Nonneg L ∧ DiagonalZero L ∧ ∀a p, (∀i,0≤p i)→0≤anchorQuad L a p := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun a p hp=>by rw [anchorQuad_eq]; exact sub_nonneg.mpr (CH_unnormalized h p hp a)⟩
  · rintro ⟨hn,hd,h⟩
    refine ⟨hn,hd,fun p hp a=>?_⟩
    have H:=h a p hp.1
    rw [anchorQuad_eq,hp.2,mul_one] at H
    exact sub_nonneg.mp H

/-- Conditional negative definiteness as in Gneiting: *all* finite
systems of points, including repetitions, and all zero-sum real weights. -/
def NegDef {X : Type u} (L : Loss X) : Prop :=
  Nonneg L ∧ DiagonalZero L ∧ SymmetricLoss L ∧
  ∀(I : Type u) [Fintype I] (y : I→X) (c : I→ℝ), (∑i,c i=0)→
    ∑i,c i*(∑j,L (y i) (y j)*c j)≤0

def DirectCND {X : Type*} [Fintype X] (L : Loss X) : Prop :=
  Nonneg L ∧ DiagonalZero L ∧ SymmetricLoss L ∧ ∀p : X→ℝ, (∑i,p i=0)→quad L p≤0

theorem direct_of_negDef {X : Type*} [Fintype X] {L : Loss X} (h : NegDef L) : DirectCND L :=
  ⟨h.1,h.2.1,h.2.2.1,fun p hp=>h.2.2.2 X id p hp⟩

def aggregate {I X : Type*} [Fintype I] [DecidableEq X] (y : I→X) (c : I→ℝ) (x : X) : ℝ :=
  ∑i,if y i=x then c i else 0

theorem aggregate_weighted {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (y : I→X) (c : I→ℝ) (f : X→ℝ) :
    (∑x,f x*aggregate y c x)=∑i,f (y i)*c i := by
  classical
  unfold aggregate
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  simp [eq_comm]

theorem aggregate_sum {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X] (y : I→X) (c : I→ℝ) :
    (∑x,aggregate y c x)=∑i,c i := by
  simpa only [one_mul] using aggregate_weighted y c (fun _=>(1:ℝ))

theorem aggregate_quad {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X] (L : Loss X)
    (y : I→X) (c : I→ℝ) :
    quad L (aggregate y c)=∑i,c i*(∑j,L (y i) (y j)*c j) := by
  unfold quad
  simp_rw [mul_comm (aggregate y c _) (mean L _ _)]
  rw [aggregate_weighted]
  apply Finset.sum_congr rfl; intro i hi
  rw [mean,aggregate_weighted,mul_comm]

theorem negDef_of_direct {X : Type*} [Fintype X] {L : Loss X} (h : DirectCND L) : NegDef L := by
  classical
  refine ⟨h.1,h.2.1,h.2.2.1,fun I _ y c hc=>?_⟩
  rw [←aggregate_quad L y c]
  exact h.2.2.2 _ ((aggregate_sum y c).trans hc)

theorem negDef_iff_direct {X : Type*} [Fintype X] (L : Loss X) : NegDef L↔DirectCND L :=
  ⟨direct_of_negDef,negDef_of_direct⟩
end
end CoverHart
