import Cylinders

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

/-- The finite coordinate indices in row n belonging to a population
of exactly k individuals. -/
def rowCoords (n k:ℕ):Finset Coord:=Finset.univ.image (fun i:Fin k=>(n,i.val))

def rowVals {k:ℕ} (x:Row k) (p:Coord):ℕ:=if h:p.2<k then x ⟨p.2,h⟩ else 0

lemma rowCoords_iff (n k:ℕ) (p:Coord):p∈rowCoords n k↔p.1=n ∧ p.2<k:=by
  rcases p with ⟨j,i⟩
  simp only [rowCoords,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨rfl,v.isLt⟩
  · rintro ⟨rfl,hi⟩
    exact ⟨⟨i,hi⟩,rfl,rfl⟩

lemma rowSet_cylinder (X:ℕ→ℕ→Ω→ℕ) (n k:ℕ) (x:Row k):
    rowSet X n k x=cylinder X (rowCoords n k) (rowVals x):=by
  ext ω
  constructor
  · intro h p hp
    obtain ⟨h1,h2⟩:p.1=n ∧ p.2<k:=(rowCoords_iff n k p).mp hp
    have hh:=congrFun (show readRow X n k ω=x from h) ⟨p.2,h2⟩
    simpa [readRow,rowVals,h1,h2] using hh
  · intro h
    change readRow X n k ω=x
    funext i
    have hi:(n,i.val)∈rowCoords n k:=(rowCoords_iff n k _).mpr ⟨rfl,i.isLt⟩
    have hh:=h _ hi
    simpa [readRow,rowVals,i.isLt] using hh

lemma rowVals_prod (A:Offspring) (n k:ℕ) (x:Row k):
    (∏ p∈rowCoords n k,A.p (rowVals x p))=rowMass A k x:=by
  unfold rowCoords
  rw [Finset.prod_image]
  · simp [rowVals,rowMass]
  · intro i hi j hj h
    exact Fin.ext (congrArg Prod.snd h)

lemma rowCoords_future_disjoint (n k:ℕ) (s:Finset Coord) (hs:∀ p∈s,n+1≤p.1):
    Disjoint (rowCoords n k) s:=by
  apply Finset.disjoint_left.mpr
  intro p hp hps
  have h1:=(rowCoords_iff n k p).mp hp
  have h2:=hs p hps
  omega

lemma cylinder_prob_mul (J:FiniteIIDArray A Ω μ) (s t:Finset Coord) (a b:Coord→ℕ)
    (hd:Disjoint s t):
    μ (cylinder J.X s a∩cylinder J.X t b)=μ (cylinder J.X s a)*μ (cylinder J.X t b):=by
  rw [cylinder_inter J.X s t a b (fun p hp ht=>False.elim (Finset.disjoint_left.mp hd hp ht))]
  rw [J.finite_independent,J.finite_independent,J.finite_independent,Finset.prod_union hd]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    simp [hp]
  · apply Finset.prod_congr rfl
    intro p hp
    have hnp:¬p∈s:=fun h=>Finset.disjoint_left.mp hd h hp
    simp [hnp]

lemma row_mass_law (J:FiniteIIDArray A Ω μ) (n k:ℕ) (x:Row k):
    μ (rowSet J.X n k x)=rowMass A k x:=by
  rw [rowSet_cylinder,J.finite_independent,rowVals_prod]

lemma row_indep_future_cyl (J:FiniteIIDArray A Ω μ) (n k:ℕ) (x:Row k) {C:Set Ω}
    (hC:C∈futureCylinders J.X (n+1)):
    μ (C∩rowSet J.X n k x)=rowMass A k x*μ C:=by
  obtain ⟨s,a,hs,rfl⟩:=hC
  rw [inter_comm,rowSet_cylinder,cylinder_prob_mul J _ _ _ _ (rowCoords_future_disjoint n k s hs),
    J.finite_independent,rowVals_prod]

lemma finite_coordinate_law (J:FiniteIIDArray A Ω μ) (n i a:ℕ):
    μ {ω|J.X n i ω=a}=A.p a:=by
  have he:cylinder J.X {(n,i)} (fun _=>a)={ω|J.X n i ω=a}:=by
    ext ω
    simp [cylinder]
  rw [←he,J.finite_independent,Finset.prod_singleton]

#print axioms row_mass_law
#print axioms row_indep_future_cyl
#print axioms finite_coordinate_law
end Branching
