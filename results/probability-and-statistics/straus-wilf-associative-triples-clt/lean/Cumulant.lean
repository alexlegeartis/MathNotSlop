import Cylinder
import Count
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

/-- Set partitions: unordered nonempty, disjoint blocks covering I.
No labels or order on the blocks and no overcounting. -/
def IsPartition {I:Type*} [DecidableEq I] [Fintype I] (P:Finset (Finset I)):Prop :=
  (∀ B∈P,B.Nonempty) ∧ ∀ i:I,∃! B:Finset I,B∈P∧i∈B

def partitions (I:Type*) [DecidableEq I] [Fintype I]:Finset (Finset (Finset I)) :=
  open Classical in univ.filter IsPartition

def coeff {I:Type*} (P:Finset (Finset I)):ℝ :=
  (-1:ℝ)^(P.card-1)*((P.card-1).factorial:ℝ)

def mixed {I Ω:Type*} [Fintype Ω] (Y:I→Ω→ℝ) (S:Finset I):ℝ :=
  expect (fun w=>∏ i∈S,Y i w)

def joint {I Ω:Type*} [DecidableEq I] [Fintype I] [Fintype Ω] (Y:I→Ω→ℝ):ℝ :=
  ∑ P∈partitions I,coeff P * ∏ B∈P,mixed Y B

def cumulant {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ)(r:ℕ):ℝ :=
  joint (fun _ : Fin r=>Y)

/-- Classical joint cumulant identities only. Uniform finite sample
spaces suffice. The mixed-moment factorization hypothesis is the
standard independent-group condition for the moment formula. -/
structure CumulantLaws : Prop where
  multilinear :
    ∀ (I J Ω:Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype Ω] [Nonempty Ω]
      (Y:I→J→Ω→ℝ),
      joint (fun i w=>∑ j,Y i j w)=∑ f:I→J,joint (fun i=>Y i (f i))
  cut_zero :
    ∀ (I Ω:Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [Nonempty Ω]
      (Y:I→Ω→ℝ) (S:Finset I), S.Nonempty→S≠univ→
      (∀ U:Finset I,mixed Y U=mixed Y (U∩S)*mixed Y (U\S))→joint Y=0
  moment_formula :
    ∀ (Ω:Type) [Fintype Ω] [Nonempty Ω] (Y:Ω→ℝ)(r:ℕ),
      moment Y r=∑ P∈partitions (Fin r),∏ B∈P,cumulant Y B.card
  first :
    ∀ (Ω:Type) [Fintype Ω] [Nonempty Ω] (Y:Ω→ℝ),cumulant Y 1=mean Y
  second :
    ∀ (Ω:Type) [Fintype Ω] [Nonempty Ω] (Y:Ω→ℝ),cumulant Y 2=variance Y
  affine :
    ∀ (Ω:Type) [Fintype Ω] [Nonempty Ω] (Y:Ω→ℝ)(a b:ℝ)(r:ℕ),2≤r →
      cumulant (fun w=>a*Y w+b) r=a^r*cumulant Y r

variable {n r:ℕ}
lemma block_exists {I:Type*} [DecidableEq I] [Fintype I]
    (P:Finset (Finset I))(hp:IsPartition P)(i:I) :
    ∃ B:Finset I,B∈P∧i∈B := (hp.2 i).exists

def blockTag {I:Type*} [DecidableEq I] [Fintype I]
    (P:Finset (Finset I))(hp:IsPartition P)(i:I):Finset I :=
  Classical.choose (block_exists P hp i)

lemma tag_mem {I:Type*} [DecidableEq I] [Fintype I]
    (P:Finset (Finset I))(hp:IsPartition P)(i:I):
    blockTag P hp i∈P∧i∈blockTag P hp i := Classical.choose_spec (block_exists P hp i)

lemma label_partition_compat {I:Type*} [DecidableEq I] [Fintype I]
    (m:I→Motif n)(P:Finset (Finset I))(hp:IsPartition P)
    (hc:∀ B∈P,CompatibleOn m B) : BlockCompatible m (blockTag P hp) := by
  intro i j he p q hh
  have hi:=tag_mem P hp i
  have hj:=tag_mem P hp j
  rw [←he] at hj
  exact hc _ hi.1 i hi.2 j hj.2 p q hh

lemma label_partition_exponent {I:Type*} [DecidableEq I] [Fintype I] [Nonempty I]
    (m:I→Motif n)(P:Finset (Finset I))(hp:IsPartition P)
    (hc:∀ B∈P,CompatibleOn m B)(hcon:Connected m) :
    (allLabels m univ).card ≤ (∑ B∈P,(allCells m B).card)+2 := by
  have hh:=connected_budget m (blockTag P hp) (label_partition_compat m P hp hc) hcon
  have hsub : allTagged m (blockTag P hp) univ ⊆
      P.biUnion (fun B=>(allCells m B).image (fun c=>(B,c))) := by
    intro z hz
    obtain ⟨i,hi,hz⟩:=mem_biUnion.mp hz
    obtain ⟨c,hc',rfl⟩:=mem_image.mp hz
    have H:=tag_mem P hp i
    exact mem_biUnion.mpr ⟨_,H.1,mem_image.mpr ⟨c,mem_biUnion.mpr ⟨i,H.2,hc'⟩,rfl⟩⟩
  have hcard : (allTagged m (blockTag P hp) univ).card≤∑ B∈P,(allCells m B).card := by
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ ∑ B∈P,((allCells m B).image (fun c=>(B,c))).card := card_biUnion_le
      _ = _ := by
        apply sum_congr rfl
        intro B hB
        exact card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)
  omega

lemma no_cut_of_disconnected (m:Tuple n r) (h:¬Connected m):
    ∃ S:Finset (Fin r),S.Nonempty∧S≠univ∧∀ i∈S,∀ j∉S,¬Share m i j := by
  unfold Connected at h
  push_neg at h
  exact h

lemma ind_joint_disconnected (law:UniformCylinderLaw)(cl:CumulantLaws)(hn:0<n)(hr:0<r)
    (m:Tuple n r)(h:¬Connected m):joint (fun i=>ind (m i))=0 := by
  classical
  haveI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  haveI : Nonempty (Fin r):=⟨⟨0,hr⟩⟩
  obtain ⟨S,hs,hS,hcut⟩:=no_cut_of_disconnected m h
  apply cl.cut_zero (Fin r) (Table n) _ S hs hS
  intro U
  change blockMom m U=blockMom m (U∩S)*blockMom m (U\S)
  have he:(U∩S)∪(U\S)=U:=by
    ext x; simp; tauto
  calc
    blockMom m U=blockMom m ((U∩S)∪(U\S)):=congrArg (blockMom m) he.symm
    _=blockMom m (U∩S)*blockMom m (U\S):=?_
  apply block_moment_factor law hn
  apply separated_cells
  intro i hi j hj
  exact hcut i (mem_inter.mp hi).2 j (mem_sdiff.mp hj).2

def connTerm (m:Tuple n r)(P:Finset (Finset (Fin r))):ℝ :=
  open Classical in if Connected m then ∏ B∈P,blockMom m B else 0

lemma connTerm_bound (law:UniformCylinderLaw)(hn:0<n)(hr:0<r)(m:Tuple n r)
    (P:Finset (Finset (Fin r)))(hp:IsPartition P):
    |connTerm m P|≤(1/(n:ℝ))^((allLabels m univ).card-2) := by
  classical
  unfold connTerm
  by_cases hc:Connected m
  · rw [if_pos hc]
    by_cases hcomp:∀ B∈P,CompatibleOn m B
    · haveI : Nonempty (Fin r):=⟨⟨0,hr⟩⟩
      have hh:=label_partition_exponent m P hp hcomp hc
      have hEq : (∏ B∈P,blockMom m B)=(1/(n:ℝ))^(∑ B∈P,(allCells m B).card) := by
        rw [←prod_pow_eq_pow_sum]
        apply prod_congr rfl
        intro B hB
        exact block_moment_compatible law hn _ _ (hcomp B hB)
      rw [hEq,abs_of_nonneg (by positivity)]
      have h1:1≤(n:ℝ):=by exact_mod_cast hn
      have hp1:1/(n:ℝ)≤1:=(div_le_iff₀ (by positivity)).mpr (by simpa using h1)
      exact pow_le_pow_of_le_one (by positivity) hp1 (by omega)
    · push_neg at hcomp
      obtain ⟨B,hB,hBad⟩:=hcomp
      have hzero : (∏ T∈P,blockMom m T)=0 :=
        prod_eq_zero hB (block_moment_incompatible m B hBad)
      rw [hzero,abs_zero]
      positivity
  · rw [if_neg hc,abs_zero]
    positivity

lemma joint_connected (law:UniformCylinderLaw)(cl:CumulantLaws)(hn:0<n)(hr:0<r)
    (m:Tuple n r):
    joint (fun i=>ind (m i)) = ∑ P∈partitions (Fin r), coeff P*connTerm m P := by
  classical
  by_cases hc:Connected m
  · unfold joint connTerm
    simp [hc,mixed,blockMom]
  · rw [ind_joint_disconnected law cl hn hr m hc]
    simp [connTerm,hc]

/-- Every fixed ordinary cumulant of actual associative triple count has
a uniform bound C_r n². No novel counting lemma is a premise. -/
theorem cumulant_quadratic (law:UniformCylinderLaw)(cl:CumulantLaws)(r:ℕ)(hr:0<r):
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,0<n → |cumulant (@X n) r|≤C*(n:ℝ)^2 := by
  classical
  let K:ℝ:=((6*r+1:ℕ):ℝ)*((6*r:ℕ):ℝ)^(6*r)
  let C:ℝ:=∑ P∈partitions (Fin r),|coeff P| * K
  have hK:0≤K:=by unfold K; positivity
  refine ⟨C,sum_nonneg (fun P _=>mul_nonneg (abs_nonneg _) hK),?_⟩
  intro n hn
  haveI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  haveI:Nonempty (Fin r):=⟨⟨0,hr⟩⟩
  have HX : cumulant (@X n) r=∑ m:Tuple n r,joint (fun i=>ind (m i)) := by
    unfold cumulant
    have he : @X n = (fun f:Table n=> ∑ m:Motif n,ind m f) := funext motif_expansion
    rw [he]
    exact cl.multilinear (Fin r) (Motif n) (Table n) (fun _=>ind)
  rw [HX]
  have hsum : (∑ m:Tuple n r,joint (fun i=>ind (m i)))=
      ∑ P∈partitions (Fin r),coeff P*∑ m:Tuple n r,connTerm m P := by
    simp_rw [joint_connected law cl hn hr]
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [hsum]
  calc
    _ ≤ ∑ P∈partitions (Fin r),|coeff P*(∑ m:Tuple n r,connTerm m P)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ P∈partitions (Fin r),|coeff P| * (K*(n:ℝ)^2) := by
      apply sum_le_sum
      intro P hP
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact weighted_tuple_count n r hn _ (fun m=>connTerm_bound law hn hr m P (mem_filter.mp hP).2)
    _ = _ := by simp [C,mul_assoc,sum_mul]

#print axioms label_partition_exponent
#print axioms cumulant_quadratic
end StrausWilf
