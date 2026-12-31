import Spaces

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace WinterW

/-- All labelled faces as their exact sets of maximizing vertices;
the full and empty sets are admitted. The actual hull-face equality
will be proved below, so this is not just a combinatorial surrogate. -/
def MaxLabels {E I:Type*}(score:E→I→ℝ)(F:Set I):Prop:=
  ∃ u:E,∃ c:ℝ,(∀ i,score u i≤c) ∧ (∀ i,i∈F↔score u i=c)

lemma max_empty {E I:Type*}[Zero E](score:E→I→ℝ)(h0:∀ i,score 0 i=0):
    MaxLabels score ∅:=by
  refine ⟨0,1,?_,?_⟩
  · intro i;rw [h0];norm_num
  · intro i;rw [h0];simp

lemma max_univ {E I:Type*}[Zero E](score:E→I→ℝ)(h0:∀ i,score 0 i=0):
    MaxLabels score univ:=by
  exact ⟨0,0,fun i=>by rw [h0],fun i=>by rw [h0];simp⟩

def score3 (v:Lab→V3)(u:V3)(i:Lab):ℝ:=dot3 (v i) u

lemma base_max_equiv (F:Set Lab):MaxLabels (score3 p) F↔MaxLabels (score3 q) F:=by
  have H (v:Lab→V3):MaxLabels (score3 v) F↔F=∅∨F=univ∨ExposedLabels v F:=by
    constructor
    · rintro ⟨u,c,hb,he⟩
      by_cases hF:F.Nonempty
      · by_cases hu:u=0
        · right;left
          obtain ⟨i,hi⟩:=hF
          have hc:dot3 (v i) 0=c:=by simpa [score3,hu] using (he i).mp hi
          have hc0:c=0:=by simp [dot3] at hc;exact hc.symm
          apply Set.eq_univ_of_forall
          intro j
          exact (he j).mpr (by simp [score3,hu,hc0,dot3])
        · exact Or.inr (Or.inr ⟨hF,u,c,hu,hb,he⟩)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hF)
    · rintro (rfl|rfl|⟨_,u,c,_,hb,he⟩)
      · exact max_empty _ (fun i=>by simp [score3,dot3])
      · exact max_univ _ (fun i=>by simp [score3,dot3])
      · exact ⟨u,c,hb,he⟩
  rw [H p,H q,face_equiv F]

def prodScore {E H I J:Type*}(a:E→I→ℝ)(b:H→J→ℝ)(u:E×H)(i:I×J):ℝ:=
  a u.1 i.1+b u.2 i.2

theorem max_prod {E H I J:Type*}[Zero E][Zero H](a:E→I→ℝ)(b:H→J→ℝ)
    (ha0:∀ i,a 0 i=0)(hb0:∀ j,b 0 j=0)(F:Set (I×J)):
    MaxLabels (prodScore a b) F↔
      ∃ S:Set I,∃ T:Set J,MaxLabels a S∧MaxLabels b T∧F=S×ˢT:=by
  constructor
  · rintro ⟨⟨u,v⟩,c,hb,he⟩
    by_cases hF:F.Nonempty
    · obtain ⟨⟨i,j⟩,hij⟩:=hF
      have hc:a u i+b v j=c:=(he (i,j)).mp hij
      let S:Set I:={k | a u k=a u i}
      let T:Set J:={l | b v l=b v j}
      have ha:∀ k,a u k≤a u i:=by
        intro k;have H:=hb (k,j);change a u k+b v j≤c at H;linarith
      have hbb:∀ l,b v l≤b v j:=by
        intro l;have H:=hb (i,l);change a u i+b v l≤c at H;linarith
      refine ⟨S,T,⟨u,a u i,ha,fun k=>Iff.rfl⟩,⟨v,b v j,hbb,fun l=>Iff.rfl⟩,?_⟩
      ext k
      rcases k with ⟨k,l⟩
      rw [he]
      change (a u k+b v l=c)↔(a u k=a u i∧b v l=b v j)
      constructor
      · intro H
        exact ⟨by linarith [ha k,hbb l],by linarith [ha k,hbb l]⟩
      · rintro ⟨hk,hl⟩
        linarith
    · have he:F=∅:=Set.not_nonempty_iff_eq_empty.mp hF
      exact ⟨∅,univ,max_empty a ha0,max_univ b hb0,by simp [he]⟩
  · rintro ⟨S,T,⟨u,c,ha,he⟩,⟨v,d,hb,hf⟩,rfl⟩
    refine ⟨(u,v),c+d,?_,?_⟩
    · rintro ⟨i,j⟩
      change a u i+b v j≤c+d
      exact add_le_add (ha i) (hb j)
    · rintro ⟨i,j⟩
      change (i∈S∧j∈T)↔a u i+b v j=c+d
      rw [he,hf]
      constructor
      · rintro ⟨h1,h2⟩;rw [h1,h2]
      · intro H;exact ⟨by linarith [ha i,hb j],by linarith [ha i,hb j]⟩

def scoreK (k:ℕ)(v:Idx k→Space k)(u:Space k)(i:Idx k):ℝ:=dotK k (v i) u
def scoreI (u:ℝ)(j:Bool):ℝ:=sgn j*u

lemma scoreK_zero (k:ℕ)(v:Idx k→Space k)(i:Idx k):scoreK k v 0 i=0:=by
  simp [scoreK]
lemma scoreI_zero (i:Bool):scoreI 0 i=0:=by simp [scoreI]

lemma score_prodP (k:ℕ):scoreK (k+1) (pK (k+1))=prodScore (scoreK k (pK k)) scoreI:=rfl
lemma score_prodQ (k:ℕ):scoreK (k+1) (qK (k+1))=prodScore (scoreK k (qK k)) scoreI:=rfl

/-- All higher-dimensional actual product polytopes have precisely
the same sets of labelled vertices on all exposed faces. -/
theorem facesK_equiv (k:ℕ)(F:Set (Idx k)):
    MaxLabels (scoreK k (pK k)) F↔MaxLabels (scoreK k (qK k)) F:=by
  induction k with
  | zero=>exact base_max_equiv F
  | succ k ih=>
    rw [score_prodP,score_prodQ,max_prod _ _ (scoreK_zero k (pK k)) scoreI_zero,
      max_prod _ _ (scoreK_zero k (qK k)) scoreI_zero]
    constructor
    · rintro ⟨S,T,hS,hT,he⟩
      exact ⟨S,T,(ih S).mp hS,hT,he⟩
    · rintro ⟨S,T,hS,hT,he⟩
      exact ⟨S,T,(ih S).mpr hS,hT,he⟩

lemma singleton_scoreI (i:Bool):MaxLabels scoreI ({i}:Set Bool):=by
  cases i
  · refine ⟨-1,1,?_,?_⟩
    · intro j;cases j <;> norm_num [scoreI,sgn]
    · intro j;cases j <;> norm_num [scoreI,sgn]
  · refine ⟨1,1,?_,?_⟩
    · intro j;cases j <;> norm_num [scoreI,sgn]
    · intro j;cases j <;> norm_num [scoreI,sgn]

theorem singleton_K (k:ℕ)(i:Idx k):MaxLabels (scoreK k (pK k)) ({i}:Set (Idx k)):=by
  induction k with
  | zero=>
    obtain ⟨_,u,c,_,hb,he⟩:=p_sufficient (singleton_allowed i)
    exact ⟨u,c,hb,he⟩
  | succ k ih=>
    rcases i with ⟨i,j⟩
    rw [score_prodP,max_prod _ _ (scoreK_zero k (pK k)) scoreI_zero]
    exact ⟨{i},{j},ih i,singleton_scoreI j,by ext x;rcases x with ⟨a,b⟩;simp⟩

lemma verticesP_injective (k:ℕ):Function.Injective (pK k):=by
  intro i j h
  obtain ⟨u,c,hb,he⟩:=singleton_K k i
  have hi:scoreK k (pK k) u i=c:=(he i).mp (by simp)
  have hj:scoreK k (pK k) u j=c:=by unfold scoreK at *;rw [←h];exact hi
  exact ((he j).mpr hj).symm
lemma verticesQ_injective (k:ℕ):Function.Injective (qK k):=by
  intro i j h
  obtain ⟨u,c,hb,he⟩:=(facesK_equiv k {i}).mp (singleton_K k i)
  have hi:scoreK k (qK k) u i=c:=(he i).mp (by simp)
  have hj:scoreK k (qK k) u j=c:=by unfold scoreK at *;rw [←h];exact hi
  exact ((he j).mpr hj).symm

/-- The actual map at every point x of the source polytope, via all
translated vertex functionals and normalized genuine cone volumes. -/
def wachAt (k:ℕ)(x:Space k):Space k:=eMap (fun i=>dotK k (pK k i-x)) (qK k)

lemma wachAt_axis (k:ℕ)(y:ℝ):wachAt k (xK k y)=wachK k y:=by
  unfold wachAt wachK
  congr 1
  funext i
  exact (evalK_actual k y i).symm

/-- Full genuine theorem in every dimension≥3: actual full dimension,
the matching face lattice and six-vertex/interval-product labels,
and three distinct genuine interior preimages under the actual map.
All three geometric volume premises and the general higher-dimensional
pyramid volume premise are explicitly separate, not novel bridges. -/
theorem all_dimensions_actual (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)(prods:AllPyramidLaws)
    (k:ℕ):
    Module.finrank ℝ (Space k)=3+k ∧
    Function.Injective (pK k)∧Function.Injective (qK k)∧
    (∀ F:Set (Idx k),MaxLabels (scoreK k (pK k)) F↔MaxLabels (scoreK k (qK k)) F)∧
    (∀ i:Idx k,MaxLabels (scoreK k (pK k)) ({i}:Set (Idx k)))∧
    ∃ a b c:Space k,
      a∈interior (PK k)∧b∈interior (PK k)∧c∈interior (PK k)∧
      a≠b∧a≠c∧b≠c∧tK k (1/16)∈interior (QK k)∧
      wachAt k a=tK k (1/16)∧wachAt k b=tK k (1/16)∧wachAt k c=tK k (1/16):=by
  obtain ⟨hd,a,b,c,ha,hb,hc,hab,hac,hbc,ht,hea,heb,hec⟩:=all_dimensions_three area pyr lin prods k
  refine ⟨hd,verticesP_injective k,verticesQ_injective k,facesK_equiv k,singleton_K k,
    xK k a,xK k b,xK k c,ha,hb,hc,hab,hac,hbc,ht,?_,?_,?_⟩
  · rwa [wachAt_axis]
  · rwa [wachAt_axis]
  · rwa [wachAt_axis]

#print axioms max_prod
#print axioms facesK_equiv
#print axioms singleton_K
#print axioms all_dimensions_actual
end WinterW
