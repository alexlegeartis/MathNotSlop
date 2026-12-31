import BlockProcess
open Set Function Matrix MeasureTheory
open scoped ENNReal BigOperators
namespace BinaryTwoBlock

-- The exact matrix convention in de Valk, printed p.123.
def matProd {d : ℕ} (A : Bool→Matrix (Fin d) (Fin d) ℝ) : Word→Matrix (Fin d) (Fin d) ℝ
| []=>1
| b::w=>A b * matProd A w

structure MatrixRep (P : Law) (d : ℕ) where
  x : Fin d→ℝ
  y : Fin d→ℝ
  A : Bool→Matrix (Fin d) (Fin d) ℝ
  norm : dotProduct (x : Fin d→ℝ) (y : Fin d→ℝ)=1
  split : A false+A true=Matrix.vecMulVec y x
  value : ∀ w,dotProduct x ((matProd A w)*ᵥy)=P.p w

def MatrixMinDim (P : Law) (d : ℕ) : Prop :=
  Nonempty (MatrixRep P d) ∧ ∀ k,Nonempty (MatrixRep P k)→d≤k

theorem matProd_vec {d : ℕ} (A : Bool→Matrix (Fin d) (Fin d) ℝ) (w : Word) (y : Fin d→ℝ) :
    matProd A w *ᵥ y=product (fun b=>Matrix.toLin' (A b)) w y := by
  induction w with
  | nil=>simp [matProd,product]
  | cons b w ih=>change (A b*matProd A w)*ᵥ y=Matrix.toLin' (A b) (product _ w y)
                 rw [←Matrix.mulVec_mulVec,ih,Matrix.toLin'_apply]

theorem dot_form {d : ℕ} (φ : (Fin d→ℝ)→ₗ[ℝ]ℝ) (v : Fin d→ℝ) :
    φ v=dotProduct (fun i=>φ (Pi.single i 1)) v := by
  have hex : v=∑ i : Fin d,v i • Pi.single i 1 := by
    funext j
    simp [Pi.single_apply,Finset.sum_ite_eq']
  conv_lhs=>rw [hex,map_sum]
  simp [dotProduct,mul_comm]

noncomputable def toMatrixRep {P : Law} {d : ℕ} (r : Rep P d) : MatrixRep P d := by
  let x : Fin d→ℝ := fun i=>r.phi (Pi.single i 1)
  let A : Bool→Matrix (Fin d) (Fin d) ℝ := fun b=>LinearMap.toMatrix' (r.A b)
  refine ⟨x,r.y,A,?_,?_,?_⟩
  · rw [←dot_form]; exact r.norm
  · ext i j
    have h := congrFun (r.split (Pi.single j 1)) i
    simpa [A,x,Matrix.vecMulVec_apply,mul_comm] using h
  · intro w
    rw [matProd_vec,←dot_form]
    have he : (fun b=>Matrix.toLin' (A b))=r.A := by funext b; simp [A]
    rw [he,r.value]

def fromMatrixRep {P : Law} {d : ℕ} (r : MatrixRep P d) : Rep P d := by
  let φ : (Fin d→ℝ)→ₗ[ℝ]ℝ := dotProductBilin ℝ ℝ r.x
  let A : Bool→(Fin d→ℝ)→ₗ[ℝ](Fin d→ℝ) := fun b=>Matrix.toLin' (r.A b)
  refine ⟨r.y,φ,A,r.norm,?_,?_⟩
  · intro v
    change r.A false*ᵥv+r.A true*ᵥv=dotProduct r.x v • r.y
    rw [←Matrix.add_mulVec,r.split,Matrix.vecMulVec_mulVec]
    exact op_smul_eq_smul _ _
  · intro w
    change dotProduct r.x (product (fun b=>Matrix.toLin' (r.A b)) w r.y)=_
    rw [←matProd_vec,r.value]

theorem minDim_matrix_iff (P : Law) (d : ℕ) : MinDim P d↔MatrixMinDim P d := by
  constructor
  · rintro ⟨⟨r⟩,h⟩
    exact ⟨⟨toMatrixRep r⟩,fun k ⟨s⟩=>h k ⟨fromMatrixRep s⟩⟩
  · rintro ⟨⟨r⟩,h⟩
    exact ⟨⟨fromMatrixRep r⟩,fun k ⟨s⟩=>h k ⟨toMatrixRep s⟩⟩

theorem exact_source_dimension (μ : Measure (Seq Bool)) [IsProbabilityMeasure μ]
    (hs : Stationary μ) (hd : OneDependent μ) {a : ℕ} (ha : 0<a) :
    ((ProcessMissing μ (run a) ∨ ProcessMissing μ (swap (run a))) →
      MatrixMinDim (processLaw μ hs hd) a) ∧
    ((ProcessMissing μ (mixed a) ∨ ProcessMissing μ (swap (mixed a))) →
      MatrixMinDim (processLaw μ hs hd) (a+1)) ∧
    ((ProcessMissing μ (alt a) ∨ ProcessMissing μ (swap (alt a))) →
      MatrixMinDim (processLaw μ hs hd) (a+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := process_minimum_dimension μ hs hd ha
  exact ⟨fun h=>(minDim_matrix_iff _ _).mp (h₁ h),fun h=>(minDim_matrix_iff _ _).mp (h₂ h),
    fun h=>(minDim_matrix_iff _ _).mp (h₃ h)⟩

theorem mixed_alt_overlap : mixed 1=alt 1 := rfl
theorem empty_word_always (P : Law) : occurs P [] := by simp [occurs,P.empty]

theorem shortest_of_avoid {P : Word→Prop} {p : Word} (h : AvoidLanguage P p) :
    ShortestMissing P p := by
  refine ⟨fun hp=>(h _).mp hp (contains_refl _),fun w hw=>(h _).mpr ?_⟩
  intro hc
  exact not_lt_of_ge (contains_length hc) hw

-- The original allowable patterns in de Valk §12 no.15 and Chapter V §7 no.2.
def DeValkAllowed (p : Word) : Prop :=
  (∃ n : ℕ,p=run n ∨ p=swap (run n)) ∨ p=[true,false,true] ∨ p=[false,true,false]

theorem two_counterexample_words : ¬DeValkAllowed (alt 2) ∧ ¬DeValkAllowed (mixed 2) := by
  constructor <;> intro h
  · rcases h with ⟨n,h|h⟩|h|h
    · have hlen := congrArg List.length h
      rw [alt_length,run_length] at hlen
      have hn : n=5 := by omega
      subst n
      contradiction
    · have hlen := congrArg List.length h
      rw [alt_length,swap_length,run_length] at hlen
      have hn : n=5 := by omega
      subst n
      contradiction
    · contradiction
    · contradiction
  · rcases h with ⟨n,h|h⟩|h|h
    · have hlen := congrArg List.length h
      rw [mixed_length,run_length] at hlen
      have hn : n=5 := by omega
      subst n
      contradiction
    · have hlen := congrArg List.length h
      rw [mixed_length,swap_length,run_length] at hlen
      have hn : n=5 := by omega
      subst n
      contradiction
    · contradiction
    · contradiction

-- Labels 1=a,2=b,0=c for the paper's first specified uniform three-letter example.
def exampleOne : Graph (Fin 3) := fun x y=>
  decide ((x=1 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1))
theorem exampleOne_language : AvoidLanguage (Readable exampleOne) (alt 2) := by
  have he : exampleOne=minGraph 3 := by
    funext x y
    fin_cases x <;> fin_cases y <;> decide
  rw [he]
  exact alt_realization (by omega : 0<2)

-- Labels 2=a,0=b,1=c for the paper's second example.
def exampleTwo : Graph (Fin 3) := fun x y=>decide ((x=2 ∧ y=2) ∨ (x=0 ∧ y=1))
def exampleTwoEquiv : Fin 3 ≃ Option (Fin 2) where
  toFun x:=if h : x.val<2 then some ⟨x.val,h⟩ else none
  invFun x:=match x with | none=>2 | some i=>⟨i.val,by have := i.isLt; omega⟩
  left_inv x:=by fin_cases x <;> rfl
  right_inv x:=by cases x with
    | none=>rfl
    | some i=>fin_cases i <;> rfl
theorem exampleTwo_eq (x y : Fin 3) :
    mixedGraph 2 (exampleTwoEquiv x) (exampleTwoEquiv y)=exampleTwo x y := by
  fin_cases x <;> fin_cases y <;> decide

theorem exampleTwo_language : AvoidLanguage (Readable exampleTwo) (mixed 2) := by
  intro w
  rw [←mixed_realization (by omega : 0<2) w]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,_,walk_map exampleTwoEquiv (fun _ _=>mem_univ _) (fun x _ y _=>exampleTwo_eq x y) h⟩
  · rintro ⟨x,y,h⟩
    refine ⟨_,_,walk_map exampleTwoEquiv.symm (fun _ _=>mem_univ _) ?_ h⟩
    intro x _ y _
    have he := (exampleTwo_eq (exampleTwoEquiv.symm x) (exampleTwoEquiv.symm y)).symm
    simpa using he

theorem explicit_counterexamples (iidExists : FiniteIidExistence) :
    ∃ μ₁ μ₂ : Measure (Seq (Fin 3)), ∃ _ : IsProbabilityMeasure μ₁,∃ _ : IsProbabilityMeasure μ₂,
      IidInput (uniformFin 3) μ₁ ∧ IidInput (uniformFin 3) μ₂ ∧
      IsProbabilityMeasure (μ₁.map (blockOutput exampleOne)) ∧
      IsProbabilityMeasure (μ₂.map (blockOutput exampleTwo)) ∧
      Stationary (μ₁.map (blockOutput exampleOne)) ∧ OneDependent (μ₁.map (blockOutput exampleOne)) ∧
      Stationary (μ₂.map (blockOutput exampleTwo)) ∧ OneDependent (μ₂.map (blockOutput exampleTwo)) ∧
      ProcessMissing (μ₁.map (blockOutput exampleOne)) (alt 2) ∧
      ProcessMissing (μ₂.map (blockOutput exampleTwo)) (mixed 2) ∧
      ¬DeValkAllowed (alt 2) ∧ ¬DeValkAllowed (mixed 2) := by
  obtain ⟨μ₁,hμ₁,hi₁,hp₁,hs₁,hd₁,hL₁⟩ := finite_factor_exists iidExists (by omega : 0<3) exampleOne
  obtain ⟨μ₂,hμ₂,hi₂,hp₂,hs₂,hd₂,hL₂⟩ := finite_factor_exists iidExists (by omega : 0<3) exampleTwo
  exact ⟨μ₁,μ₂,hμ₁,hμ₂,hi₁,hi₂,hp₁,hp₂,hs₁,hd₁,hs₂,hd₂,
    shortest_of_avoid (fun w=>(hL₁ w).trans (exampleOne_language w)),
    shortest_of_avoid (fun w=>(hL₂ w).trans (exampleTwo_language w)),two_counterexample_words⟩

#print axioms exact_source_dimension
#print axioms explicit_counterexamples
#print axioms exampleOne_language
#print axioms exampleTwo_language
end BinaryTwoBlock
