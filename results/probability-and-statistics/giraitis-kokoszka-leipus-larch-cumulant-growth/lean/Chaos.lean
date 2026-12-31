import Model
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
namespace Larch
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset Filter Topology
lemma tailTimes_lt (t : ℤ) (p : List ℕ) : ∀ a∈tailTimes t p,a<t := by
  induction p generalizing t with
  | nil => simp [tailTimes]
  | cons j js ih =>
    intro a ha
    simp only [tailTimes,List.mem_cons] at ha
    rcases ha with rfl|ha
    · omega
    · have H := ih (t-(j:ℤ)-1) a ha
      omega
lemma times_sorted (t : ℤ) (p : List ℕ) : (times t p).Pairwise (fun a b=>b<a) := by
  induction p generalizing t with
  | nil => simp [times,tailTimes]
  | cons j js ih =>
    change (t::times (t-(j:ℤ)-1) js).Pairwise (fun a b=>b<a)
    rw [List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro a ha
    exact tailTimes_lt t (j::js) a ha
lemma times_nodup (t : ℤ) (p : List ℕ) : (times t p).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (times_sorted t p).imp (fun h=>ne_of_gt h)
lemma times_length (t : ℤ) (p : List ℕ) : (times t p).length=p.length+1 := by
  induction p generalizing t with
  | nil => rfl
  | cons j js ih =>
    change (t::times (t-(j:ℤ)-1) js).length=(j::js).length+1
    simp [ih]
lemma tailTimes_inj (t : ℤ) : Function.Injective (tailTimes t) := by
  intro p q he
  induction p generalizing q t with
  | nil =>
    cases q with
    | nil => rfl
    | cons j js => simp [tailTimes] at he
  | cons i is ih =>
    cases q with
    | nil => simp [tailTimes] at he
    | cons j js =>
      simp only [tailTimes,List.cons.injEq] at he
      have hij : i=j := by omega
      subst j
      exact congrArg (List.cons i) (ih _ he.2)
lemma times_perm_inj (t : ℤ) {p q : List ℕ} (H : (times t p).Perm (times t q)) : p=q := by
  have E := List.Perm.eq_of_pairwise' (r:=fun a b : ℤ=>b≤a)
    ((times_sorted t p).imp (fun h=>h.le)) ((times_sorted t q).imp (fun h=>h.le)) H
  exact tailTimes_inj t (List.cons.inj E).2

def pathOf {K m : ℕ} (f : Fin m→Fin K) : List ℕ := List.ofFn (fun j=>(f j).val)
lemma pathOf_inj {K m : ℕ} : Function.Injective (@pathOf K m) := by
  intro f g he
  have H := List.ofFn_injective he
  funext j
  exact Fin.ext (congrFun H j)
lemma pathOf_length {K m : ℕ} (f : Fin m→Fin K) : (pathOf f).length=m := by simp [pathOf]
lemma weight_pathOf {K m : ℕ} (b : ℕ→ℝ) (f : Fin m→Fin K) :
    weight b (pathOf f)=∏ j,b (f j).val := by simp [weight,pathOf,List.map_ofFn,List.prod_ofFn]
def orderTerm (b : ℕ→ℝ) (K m : ℕ) (t : ℤ) (x : Ω) : ℝ :=
  ∑ f : Fin m→Fin K,weight b (pathOf f)*monomial x (times t (pathOf f))
lemma returnTrunc_orders (b : ℕ→ℝ) (K : ℕ) (t : ℤ) (x : Ω) :
    returnTrunc b K t x=∑ m∈Finset.range (K+1),orderTerm b K m t x := by
  classical
  unfold returnTrunc
  change (∑ p∈(paths K).attach,weight b p.1*monomial x (times t p.1))=_
  rw [Finset.sum_attach (paths K) (fun p : List ℕ=>weight b p*monomial x (times t p)),paths,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    unfold pathFinset orderTerm
    rw [Finset.sum_image]
    · rfl
    · intro f _ g _ he
      exact pathOf_inj he
  · intro m hm n hn hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have H1 := ((pathFinset_iff K m p).mp hp).1
    have H2 := ((pathFinset_iff K n p).mp hq).1
    exact hne (H1.symm.trans H2)

lemma coeff_sq_sum (b : ℕ→ℝ) (K m : ℕ) :
    (∑ f : Fin m→Fin K,weight b (pathOf f)^2)= (∑ j : Fin K,b j.val^2)^m := by
  classical
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro f _
  rw [weight_pathOf,Finset.prod_pow]
lemma coeff_sq_bound (b : ℕ→ℝ) (hb : Summable (fun j=>b j^2))
    (hsmall : (∑' j,b j^2)<1/100) (K m : ℕ) :
    (∑ f : Fin m→Fin K,weight b (pathOf f)^2)≤(1/100:ℝ)^m := by
  rw [coeff_sq_sum]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>sq_nonneg _) _ _
  change (∑ j : Fin K,(fun x : ℕ=>b x^2) j.val)≤_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>b j^2) K]
  exact (hb.sum_le_tsum _ (fun j _=>sq_nonneg (b j))).trans hsmall.le

/-- Nelson's L^10 Gaussian hypercontractivity for finite homogeneous chaos, with
orthogonality of distinct square-free Gaussian monomials built in as the norm formula.
This statement is general in the factor positions and coefficients, not specific to LARCH.
The factor 3^q is exactly (10-1)^(q/2). -/
def NelsonTen : Prop := ∀ μ : Measure Ω, GaussianLaw μ →
  ∀ (I : Type) [Fintype I] (q : ℕ) (w : I→ℝ) (L : I→List ℤ),
    (∀ a,(L a).length=q∧(L a).Nodup) →
    (∀ a b,(L a).Perm (L b)→a=b) →
    MemLp (fun x=>∑ a,w a*monomial x (L a)) 10 μ ∧
    eLpNorm (fun x=>∑ a,w a*monomial x (L a)) 10 μ ≤
      ENNReal.ofReal ((3:ℝ)^q*Real.sqrt (∑ a,w a^2))
lemma order_nelson (nelson : NelsonTen) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (K m : ℕ) (t : ℤ) :
    MemLp (orderTerm b K m t) 10 μ ∧
    eLpNorm (orderTerm b K m t) 10 μ ≤ ENNReal.ofReal ((3:ℝ)^(m+1)*Real.sqrt (∑ f : Fin m→Fin K,weight b (pathOf f)^2)) := by
  apply nelson μ hμ _ (m+1) (fun f=>weight b (pathOf f)) (fun f=>times t (pathOf f))
  · intro f
    exact ⟨(times_length t _).trans (by rw [pathOf_length]),times_nodup t _⟩
  · intro f g h
    exact pathOf_inj (times_perm_inj t h)

lemma order_norm_bound (nelson : NelsonTen) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (hb : Summable (fun j=>b j^2)) (hsmall : (∑' j,b j^2)<1/100)
    (K m : ℕ) (t : ℤ) :
    MemLp (orderTerm b K m t) 10 μ ∧
    eLpNorm (orderTerm b K m t) 10 μ ≤ ENNReal.ofReal (3*(1/2:ℝ)^m) := by
  obtain ⟨hLp,H⟩ := order_nelson nelson hμ b K m t
  refine ⟨hLp,H.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hsqrt : Real.sqrt (∑ f : Fin m→Fin K,weight b (pathOf f)^2)≤(1/10:ℝ)^m := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have E : (((1/10:ℝ)^m)^2)=(1/100:ℝ)^m := by
      rw [←pow_mul,mul_comm,pow_mul]; norm_num
    rw [E]
    exact coeff_sq_bound b hb hsmall K m
  calc
    _ ≤ (3:ℝ)^(m+1)*(1/10:ℝ)^m := by gcongr
    _ = 3*(3/10:ℝ)^m := by
      rw [pow_succ]
      calc
        _ = 3*((3:ℝ)^m*(1/10:ℝ)^m) := by ring
        _ = _ := by rw [←mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

lemma geometric_half (n : ℕ) : (∑ m∈Finset.range n,3*(1/2:ℝ)^m)≤6 := by
  have H : (∑ m∈Finset.range n,3*(1/2:ℝ)^m)=6*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [H]
  have h : 0≤(1/2:ℝ)^n := by positivity
  linarith

theorem returnTrunc_uniform10 (nelson : NelsonTen) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (hb : Summable (fun j=>b j^2)) (hsmall : (∑' j,b j^2)<1/100)
    (t : ℤ) (K : ℕ) :
    MemLp (returnTrunc b K t) 10 μ ∧ eLpNorm (returnTrunc b K t) 10 μ≤ENNReal.ofReal 6 := by
  have hF : returnTrunc b K t = ∑ m∈Finset.range (K+1),orderTerm b K m t := by
    funext x
    rw [returnTrunc_orders]
    simp
  rw [hF]
  have HH (m : ℕ) : MemLp (orderTerm b K m t) 10 μ ∧
      eLpNorm (orderTerm b K m t) 10 μ≤ENNReal.ofReal (3*(1/2:ℝ)^m) :=
    order_norm_bound nelson hμ b hb hsmall K m t
  refine ⟨?_,?_⟩
  · exact memLp_finsetSum' (Finset.range (K+1)) (fun m _=>(HH m).1)
  · calc
      _ ≤ ∑ m∈Finset.range (K+1),eLpNorm (orderTerm b K m t) 10 μ :=
        eLpNorm_sum_le (fun m _=>(HH m).1.aestronglyMeasurable) (by norm_num)
      _ ≤ ∑ m∈Finset.range (K+1),ENNReal.ofReal (3*(1/2:ℝ)^m) :=
        Finset.sum_le_sum (fun m _=>(HH m).2)
      _ = ENNReal.ofReal (∑ m∈Finset.range (K+1),3*(1/2:ℝ)^m) :=
        (ENNReal.ofReal_sum_of_nonneg fun m _=>by positivity).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (geometric_half (K+1))

theorem returnTrunc_L8 (nelson : NelsonTen) (upgrade : LpUpgrade) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (hb : Summable (fun j=>b j^2)) (hsmall : (∑' j,b j^2)<1/100)
    {R σ : ℤ→Ω→ℝ} (model : LarchModel μ b R σ) (t : ℤ) :
    MemLp (R t) 8 μ ∧ (∀ n,MemLp (returnTrunc b n t) 8 μ) ∧
      convergesLp μ 8 (fun n=>returnTrunc b n t) (R t) :=
  upgrade μ hμ.probability (fun n=>returnTrunc b n t) (R t)
    (fun n=>(returnTrunc_uniform10 nelson hμ b hb hsmall t n).1) (model.returnLp2 t)
    ⟨ENNReal.ofReal 6,ENNReal.ofReal_lt_top,fun n=>(returnTrunc_uniform10 nelson hμ b hb hsmall t n).2⟩
    (model.expansionL2 t)
end
end Larch
#print axioms Larch.returnTrunc_uniform10
#print axioms Larch.returnTrunc_L8
