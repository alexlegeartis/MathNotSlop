import Prep
import Mathlib.Data.Finset.Sort
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Metric Classical
open scoped BigOperators
namespace CMP

local notation "Xb" => Budget.X

/-- Known source characterization uniformly for strictly increasing knots,
n=m+k with m>0 and k≥2, p7-8 of Cibulka–Matoušek–Paták v1. -/
def KnownSource : Prop :=
  ∀ m k (x:QV (m+k)), StrictMono x→0<m→(hk:2  ≤  k)→KnownKS (show 0<k by omega) x

lemma fits_qgap {n B:ℕ} {y:QV n} (hy:∀ j,Fits (y j) B) :
    Fits (qgap y) (2*B+2) := by
  unfold qgap
  have hmem:=Finset.max'_mem (qinversions y) (by unfold qinversions; simp)
  have h:Fits ((qinversions y).max' (by unfold qinversions; simp)) (2*B+1) := by
    rcases Finset.mem_insert.mp hmem with hz|hm
    · rw [hz]; exact fits_zero.mono (Nat.zero_le _)
    · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hm
      rw [←he]
      simpa [two_mul] using (hy p.1).sub (hy p.2)
  have h2:Fits 2 1:=fits_nat_bound 2 1 (by norm_num)
  exact h.div h2

/-- At most n² pair differences / maxima and one final division by two.
Each difference and comparison argument fits in 2B+1 bits. -/
def oneOrderCharge (op:Budget) (n B:ℕ) : ℕ :=
  (3*(n*n+1))*op.eval (2*B+3)+2*B+2

def orderOneBound (op:Budget) : Budget :=
  3*(Xb*Xb+1)*(.comp op (2*Xb+3))+2*Xb+2

lemma oneOrderCharge_bound (op:Budget) {n B s:ℕ} (hn:n  ≤  s) (hB:B  ≤  s) :
    oneOrderCharge op n B  ≤  (orderOneBound op).eval s := by
  unfold oneOrderCharge
  simp [orderOneBound]
  have h1:3*(n*n+1) ≤ 3*(s*s+1):=by gcongr
  have h2:=op.monotone (show 2*B+3 ≤ 2*s+3 by omega)
  exact Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul_left 2 hB)

/-- One sorted exact instance, including the elementary small and large
orders, with the actual value and conservative primitive cost charge. -/
structure ApproxAnswer {n:ℕ} (k:ℕ) (x y:QV n) (s:ℕ) where
  value : ℚ
  steps : ℕ
  outputFit : Fits value (steps+1)
  correct : |(value:ℝ)-delta k x (rvec y)|  ≤  (2:ℝ)⁻¹^s

/-- Uniform dyadic approximation with a polynomial cost in n,k,input-bit
bound and s. Every branch is explicit: prefix gap at order one; zero at
degree large enough; otherwise the very same audited spline optimizer. -/
theorem all_sorted_polytime {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    (I:KnownInverse) (G:KnownGLS) (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:Budget,∀ n k (x y:QV n) (B s:ℕ), StrictMono x→0<k→
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ A:ApproxAnswer k x y s,A.steps  ≤  P.eval (n+k+B+s) := by
  obtain ⟨P,hP⟩:=complete_polytime_nontrivial R op I G
  refine ⟨P+orderOneBound op+1,?_⟩
  intro n k x y B s hx hk hxB hyB
  by_cases hk1:k=1
  · subst k
    refine ⟨⟨qgap y,oneOrderCharge op n B,(fits_qgap hyB).mono (by unfold oneOrderCharge; omega),?_⟩,?_⟩
    · rw [order_one_distance hx y,sub_self,abs_zero]
      positivity
    · have h:=oneOrderCharge_bound op (n:=n) (B:=B) (s:=n+1+B+s) (by omega) (by omega)
      simp; omega
  · have hk2:2  ≤  k:=by omega
    by_cases hkn:n  ≤  k
    · refine ⟨⟨0,1,fits_zero.mono (by norm_num),?_⟩,?_⟩
      · rw [large_order_distance PL hx hk2 hkn,show ((0:ℚ):ℝ)=0 by norm_num,sub_self,abs_zero]
        positivity
      · simp
    · have hnk:k  ≤  n:=by omega
      obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hnk
      have he:n=m+k:=by omega
      clear hm
      subst n
      have hm0:0<m:=by omega
      let hKS:=KS m k x hx hm0 hk2
      obtain ⟨hcorrect,hcost⟩:=hP m k x y B s hx hm0 hk2 hKS hxB hyB
      refine ⟨⟨optValue R op G hx hm0 hk2 hKS B y s,prepTime I op x y B+optTime R op G hx hk2 hKS B y s,
        (optValue_fits R op G hx hm0 hk2 hKS B y s).mono (by omega),hcorrect⟩,?_⟩
      have h2:=hcost.trans (P.monotone (show m+k+B+s  ≤  m+k+k+B+s by omega))
      simp; omega

lemma sorted_nonempty_heights (KS:KnownSource) (PL:KnownPolynomialInterpolation)
    {n k:ℕ} {x:QV n} (hx:StrictMono x) (hk:0<k) : (heights k x).Nonempty := by
  by_cases h1:k=1
  · subst k
    exact ⟨0,monotone_extend hx (fun i j hij=>le_rfl)⟩
  · have hk2:2  ≤  k:=by omega
    by_cases hn:n  ≤  k
    · exact ⟨0,PL n k x 0 hx hk2 hn⟩
    · obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le (show k  ≤  n by omega)
      have he:n=m+k:=by omega
      clear hm
      subst n
      have hmp:0<m:=by omega
      exact ⟨0,zero_mem_heights hx (KS m k x hx hmp hk2)⟩

/-- The exact original YES/NO result at any positive dyadic tolerance, with
two additional precision bits and a strict feasible margin. -/
theorem original_sorted_decision {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    (I:KnownInverse) (G:KnownGLS) (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:Budget,∀ n k (x y:QV n) (B s:ℕ), StrictMono x→0<k→
      (∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ ans:Bool,∃ steps:ℕ, ValidAnswer k x (rvec y) ((2:ℝ)⁻¹^s) ans ∧ steps  ≤  P.eval (n+k+B+s) := by
  obtain ⟨P,hP⟩:=all_sorted_polytime R op I G KS PL
  let P2:Budget:=.comp P (Xb+2)
  refine ⟨P2+(Xb+3)*(.comp op (P2+Xb+3)),?_⟩
  intro n k x y B s hx hk hxb hyb
  obtain ⟨A,hcost⟩:=hP n k x y B (s+2) hx hk hxb hyb
  let eps:ℚ:=(2:ℚ)⁻¹^s
  have heps:0<eps:=by unfold eps; positivity
  have hE:(eps:ℝ)=(2:ℝ)⁻¹^s:=by unfold eps; push_cast; rfl
  have herror:|(A.value:ℝ)-delta k x (rvec y)|  ≤  (eps:ℝ)/4:=by
    rw [hE]
    have h:=A.correct
    rw [pow_add] at h
    norm_num at h
    calc
      _   ≤   (2:ℝ)⁻¹^s * (1/4):=by simpa [one_div] using h
      _ = _ := by ring
  have hvalid:=decision_correct heps (sorted_nonempty_heights KS PL hx hk) herror
  let charge:=A.steps+(s+3)*op.eval (A.steps+s+3)
  refine ⟨decision A.value eps,charge,?_ ,?_⟩
  · rwa [hE] at hvalid
  · let N:=n+k+B+s
    have h2:A.steps ≤ P2.eval N:=by
      change A.steps ≤ P.eval (N+2)
      exact hcost.trans (P.monotone (by dsimp [N] <;> omega))
    change charge ≤ (P2+(Xb+3)*(.comp op (P2+Xb+3))).eval N
    simp only [ev_add,ev_mul,ev_comp,ev_X,ev_3]
    exact Nat.add_le_add h2 (Nat.mul_le_mul (by dsimp [N] <;> omega)
      (op.monotone (by omega)))

/-- A duplicate-discarding sorted list has a surjective map from the
original point indices that preserves both coordinates. This logical
transfer is exact for interpolation and vertical perturbations. -/
structure Normalization {n d:ℕ} (x y:QV n) (X Y:QV d) where
  index : Fin n→Fin d
  surj : Function.Surjective index
  xeq : ∀ i,x i=X (index i)
  yeq : ∀ i,y i=Y (index i)
  sorted : StrictMono X

/-- Sorted distinct nodes are obtained by enumerating the finite image of
the original abscissae. The consistent-height hypothesis ensures that
the selected representative has the exact original value. -/
theorem normalize_exists {n:ℕ} (x y:QV n)
    (h:∀ i j,x i=x j→y i=y j) :
    ∃ d ≤ n,∃ X Y:QV d, Nonempty (Normalization x y X Y) := by
  let U:Finset ℚ:=Finset.univ.image x
  let d:=U.card
  let e:=U.orderIsoOfFin (k:=d) rfl
  let X:QV d:=fun j=>(e j:ℚ)
  let idx:Fin n→Fin d:=fun i=>e.symm ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hidx:∀ i,X (idx i)=x i:=by
    intro i
    unfold X idx
    rw [e.apply_symm_apply]
  have hsurj:Function.Surjective idx:=by
    intro j
    have hm:(e j:ℚ)∈U:=(e j).2
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hm
    refine ⟨i,e.symm_apply_eq.mpr ?_⟩
    exact Subtype.ext he
  let Y:QV d:=fun j=>y (Classical.choose (hsurj j))
  have hY:∀ i,y i=Y (idx i):=by
    intro i
    unfold Y
    apply h
    rw [←hidx i,←hidx (Classical.choose (hsurj (idx i))),Classical.choose_spec (hsurj (idx i))]
  have hX:StrictMono X:=fun i j hij=>e.strictMono hij
  have hd:d ≤ n:=by unfold d U; exact Finset.card_image_le.trans (by simp)
  exact ⟨d,hd,X,Y,⟨⟨idx,hsurj,fun i=>(hidx i).symm,hY,hX⟩⟩⟩

lemma normalize_exact {n d k:ℕ} {x y:QV n} {X Y:QV d} (N:Normalization x y X Y) :
    Interpolable k x (rvec y) ↔ Interpolable k X (rvec Y) := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,hf,fun j=>?_⟩
    obtain ⟨i,rfl⟩:=N.surj j
    simpa [rvec,N.xeq i,N.yeq i] using he i
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,fun i=>by simpa [rvec,N.xeq i,N.yeq i] using he (N.index i)⟩

lemma normalize_answer {n d k:ℕ} {x y:QV n} {X Y:QV d} (N:Normalization x y X Y)
    {eps:ℝ} {ans:Bool} (h:ValidAnswer k X (rvec Y) eps ans) :
    ValidAnswer k x (rvec y) eps ans := by
  constructor
  · intro hfalse hinterp
    exact h.1 hfalse ((normalize_exact N).mp hinterp)
  · intro htrue
    obtain ⟨z,⟨f,hf,he⟩,hc⟩:=h.2 htrue
    refine ⟨fun i=>z (N.index i),⟨f,hf,fun i=>by rw [N.xeq i]; exact he _⟩,fun i=>?_⟩
    simpa [rvec,N.yeq i] using hc (N.index i)

/-- The NO branch for inconsistent repeated abscissae satisfies the literal
original implication, even if a perturbed instance could be feasible. -/
lemma duplicate_answer {n k:ℕ} {x y:QV n} {i j:Fin n} (hx:x i=x j) (hy:y i≠y j) (eps:ℝ) :
    ValidAnswer k x (rvec y) eps false :=
  ⟨fun _=>inconsistent_duplicate hx (by intro h; apply hy; change (y i:ℝ)=(y j:ℝ) at h; exact_mod_cast h),by simp⟩

/-- Approximate interpolation decisions for arbitrary enumerated rational
point sets; duplicate inconsistencies trigger NO, otherwise the sorted
distinct representative is used. Insertion sorting, height comparisons,
and duplicate removal are bounded by quadratic elementary loop cost. -/
theorem original_all_points {S:SignTest} (R:KnownRootComplexity S) (op:Budget)
    (I:KnownInverse) (G:KnownGLS) (KS:KnownSource) (PL:KnownPolynomialInterpolation) :
    ∃ P:Budget,∀ n k (x y:QV n) (B s:ℕ),0<k→(∀ j,Fits (x j) B)→(∀ j,Fits (y j) B)→
      ∃ ans:Bool,∃ steps:ℕ,ValidAnswer k x (rvec y) ((2:ℝ)⁻¹^s) ans∧steps ≤ P.eval (n+k+B+s) := by
  obtain ⟨P,hP⟩:=original_sorted_decision R op I G KS PL
  let sortBound:Budget:=(Xb+1)*(Xb+1)*(.comp op (Xb+1))*4
  refine ⟨P+sortBound,?_⟩
  intro n k x y B s hk hx hy
  let N:=n+k+B+s
  let pre:ℕ:=4*(n+1)*(n+1)*op.eval (B+1)
  have hpre:pre ≤ sortBound.eval N:=by
    simp only [pre,sortBound,ev_add,ev_mul,ev_comp,ev_X,ev_1,ev_4]
    have h1:(n+1)*(n+1) ≤ (N+1)*(N+1):=Nat.mul_le_mul (by dsimp [N] <;> omega) (by dsimp [N] <;> omega)
    have h2:=op.monotone (show B+1 ≤ N+1 by dsimp [N] <;> omega)
    calc
      _ = ((n+1)*(n+1)*op.eval (B+1))*4 := by ring
      _  ≤  _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
  by_cases h:∀ i j,x i=x j→y i=y j
  · obtain ⟨d,hd,X,Y,⟨Norm⟩⟩:=normalize_exists x y h
    have hX:∀ j,Fits (X j) B:=by
      intro j; obtain ⟨i,rfl⟩:=Norm.surj j; rw [←Norm.xeq]; exact hx i
    have hY:∀ j,Fits (Y j) B:=by
      intro j; obtain ⟨i,rfl⟩:=Norm.surj j; rw [←Norm.yeq]; exact hy i
    obtain ⟨ans,steps,hans,hcost⟩:=hP d k X Y B s Norm.sorted hk hX hY
    exact ⟨ans,steps+pre,normalize_answer Norm hans,Nat.add_le_add
      (hcost.trans (P.monotone (show d+k+B+s ≤ N by dsimp [N]; omega))) hpre⟩
  · push_neg at h
    obtain ⟨i,j,hxij,hyij⟩:=h
    refine ⟨false,pre,duplicate_answer hxij hyij _,?_⟩
    simp only [ev_add]
    exact hpre.trans (show sortBound.eval N ≤ P.eval N+sortBound.eval N from Nat.le_add_left _ _)

lemma valid_answer_weaken {n k:ℕ} {x:QV n} {y:V n} {eps E:ℝ} {ans:Bool}
    (h:ValidAnswer k x y eps ans) (he:eps ≤ E) : ValidAnswer k x y E ans :=
  ⟨h.1,fun ha=>by obtain ⟨z,hz,hc⟩:=h.2 ha; exact ⟨z,hz,fun i=>(hc i).trans he⟩⟩

#print axioms original_sorted_decision
#print axioms normalize_answer
#print axioms original_all_points
end CMP
