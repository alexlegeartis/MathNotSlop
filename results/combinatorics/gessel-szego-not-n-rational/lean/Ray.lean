import Obstruction
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
open MvPolynomial Finset Set
open scoped BigOperators Classical
namespace GS
noncomputable section
variable {σ : Type*}

def monWeight (x:σ→ℝ) (n:σ→₀ℕ) : ℝ := n.prod fun i a=>x i^a
lemma monWeight_add (x:σ→ℝ) (m n:σ→₀ℕ) :
    monWeight x (m+n)=monWeight x m*monWeight x n := by
  unfold monWeight
  exact Finsupp.prod_add_index' (fun i=>pow_zero _) (fun i a b=>pow_add _ _ _)

def term (f:PS σ) (x:σ→ℝ) (n:σ→₀ℕ) : ℝ :=
  MvPowerSeries.coeff n f*monWeight x n

/-- Literal coefficientwise convergence of a multivariate series at x. -/
def HasValue (f:PS σ) (x:σ→ℝ) (v:ℝ) : Prop := HasSum (term f x) v
lemma value_one (x:σ→ℝ) : HasValue 1 x 1 := by
  unfold HasValue
  convert hasSum_ite_eq (0:σ→₀ℕ) (1:ℝ) using 1
  funext n
  by_cases hn : n=0
  · subst n; simp [term,monWeight]
  · simp [term,hn,MvPowerSeries.coeff_one]

lemma value_add {f g:PS σ} {x:σ→ℝ} {a b:ℝ}
    (hf:HasValue f x a) (hg:HasValue g x b) : HasValue (f+g) x (a+b) := by
  unfold HasValue at *
  convert hf.add hg using 1
  funext n
  simp [term,add_mul]

lemma value_monomial_mul (n:σ→₀ℕ) (c:ℝ) {f:PS σ} {x:σ→ℝ} {v:ℝ}
    (hf:HasValue f x v) :
    HasValue (lift (MvPolynomial.monomial n c)*f) x (MvPolynomial.eval x (MvPolynomial.monomial n c)*v) := by
  unfold HasValue at *
  have hm:lift (MvPolynomial.monomial n c)=MvPowerSeries.monomial n c := MvPolynomial.coe_monomial _ _
  rw [hm,eval_monomial]
  let g : (σ→₀ℕ)→(σ→₀ℕ) := fun j=>n+j
  have hg:Function.Injective g := fun a b h=>add_left_cancel h
  apply (hg.hasSum_iff (f:=term (MvPowerSeries.monomial n c*f) x) (by
    intro m hm
    have H:¬n≤m := fun H=>hm ⟨m-n,add_tsub_cancel_of_le H⟩
    simp [term,MvPowerSeries.coeff_monomial_mul,H])).mp
  have H : term (MvPowerSeries.monomial n c*f) x ∘ g = (fun j=>(c*monWeight x n)*term f x j) := by
    funext j
    change term (MvPowerSeries.monomial n c*f) x (n+j)=(c*monWeight x n)*term f x j
    simp only [term,MvPowerSeries.coeff_add_monomial_mul,monWeight_add]
    ring
  rw [H]
  exact hf.mul_left (c*monWeight x n)

theorem value_poly_mul (p:MvPolynomial σ ℝ) {f:PS σ} {x:σ→ℝ} {v:ℝ}
    (hf:HasValue f x v) : HasValue (lift p*f) x (MvPolynomial.eval x p*v) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n c=>exact value_monomial_mul n c hf
  | add p q hp hq=>
    rw [map_add,add_mul,map_add,add_mul]
    exact value_add hp hq
lemma value_poly (p:MvPolynomial σ ℝ) (x:σ→ℝ) : HasValue (lift p) x (MvPolynomial.eval x p) := by
  simpa using value_poly_mul p (value_one x)

lemma term_abs_le {f:PS σ} {w:σ→ℝ} {a b:ℝ} (ha:0≤a) (hab:a≤b) (hw:∀ i,0≤w i)
    (n:σ→₀ℕ) : |term f (fun i=>a*w i) n|≤|term f (fun i=>b*w i) n| := by
  simp only [term,abs_mul,monWeight,Finsupp.prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have H (t:ℝ) (ht:0≤t):0≤∏ i∈n.support,(t*w i)^n i := by
    exact prod_nonneg fun i hi=>pow_nonneg (mul_nonneg ht (hw i)) _
  rw [abs_of_nonneg (H a ha),abs_of_nonneg (H b (ha.trans hab))]
  exact prod_le_prod (fun i hi=>pow_nonneg (mul_nonneg ha (hw i)) _)
    (fun i hi=>pow_le_pow_left₀ (mul_nonneg ha (hw i)) (mul_le_mul_of_nonneg_right hab (hw i)) _)

def RayConverges (f:PS σ) (w:σ→ℝ) (R:ℝ) : Prop :=
  ∀ t∈Ioo 0 R, ∃ v,HasValue f (fun i=>t*w i) v

lemma Expr.bound_of_convergence (e:Expr σ) (he:e.Proper) (w:σ→ℝ) (hw:∀ i,0<w i)
    (R:ℝ) (hc:RayConverges e.series w R) : e.InteriorBound w R := by
  intro s hs
  obtain ⟨v,hv⟩:=hc s hs
  let a:=s/2
  have ha:a∈Ioo 0 s:=⟨half_pos hs.1,half_lt_self hs.1⟩
  let B:=∑' n, |term e.series (fun i=>s*w i) n|
  refine ⟨a,ha,B,?_⟩
  intro t ht hg
  have htpos:=ha.1.trans_le ht.1
  obtain ⟨u,hu⟩:=hc t ⟨htpos,ht.2.trans hs.2⟩
  have hD:=value_poly_mul e.den hu
  rw [mul_comm,Expr.series_den e he] at hD
  have hN:=value_poly e.num (fun i=>t*w i)
  have H := hD.unique hN
  change e.D w t*u=e.N w t at H
  have HH : e.val w t=u := (div_eq_iff hg.dpos.ne').mpr (by linarith only [H])
  rw [HH,←hu.tsum_eq]
  exact hu.summable.tsum_le_tsum (fun n=>(le_abs_self _).trans (term_abs_le htpos.le ht.2.le (fun i=>(hw i).le) n)) hv.summable.abs

/-- Exact general reduced-denominator obstruction for a convergent ray,
    expressed with formal series and literal unconditional coefficient sums. -/
theorem ray_factor_obstruction (f:PS σ) (hf:RealRat f)
    (P D q:MvPolynomial σ ℝ) (hId:lift D*f=lift P)
    (hP:P≠0) (hPrime:Prime q) (hq:q∣D) (hno:¬q∣P)
    (w:σ→ℝ) (hw:∀ i,0<w i) (R:ℝ) (hR:0<R)
    (hc:RayConverges f w R)
    (hdouble:(Polynomial.X-Polynomial.C R)^2∣radial w q) : False := by
  rcases hf.rep with hz|⟨e,he,rfl⟩
  · rw [hz,mul_zero] at hId
    exact hP (MvPolynomial.coe_injective σ ℝ (by simpa using hId.symm))
  have hden:=Expr.series_den e he
  have H:D*e.num=P*e.den := by
    apply MvPolynomial.coe_injective σ ℝ
    change lift (D*e.num)=lift (P*e.den)
    rw [map_mul,map_mul,←hden,←mul_assoc,hId]
  exact Expr.reduced_factor_obstruction e he w hw R hR P D q H hPrime hq hno
    (Expr.bound_of_convergence e he w hw R hc) hdouble

#print axioms value_poly_mul
#print axioms Expr.bound_of_convergence
#print axioms ray_factor_obstruction
end
end GS
