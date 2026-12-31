import Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

/-- The entire nonnegative integer offspring law, with total mass one
and finite first moment strictly greater than one. No variance/moment
other than the first is assumed. -/
structure Offspring where
  p : ℕ→E
  total : ∑' n,p n=1
  finite_mean : (∑' n,p n*(n:E))≠⊤
  supercritical : 1<(∑' n,p n*(n:E)).toReal

def meanE (A:Offspring):E:=∑' n,A.p n*(n:E)
def mean (A:Offspring):ℝ:=(meanE A).toReal

abbrev Row (k:ℕ):Type:=Fin k→ℕ

/-- Actual finite product probability law of k independently sampled
integer offspring. -/
def rowMass (A:Offspring) (k:ℕ) (x:Row k):E:=∏ i:Fin k,A.p (x i)

def rowExpect (A:Offspring) (k:ℕ) (f:Row k→E):E:=∑' x,rowMass A k x*f x
def rowProb (A:Offspring) (k:ℕ) (P:Row k→Prop):E:=rowExpect A k (ind P)

lemma rowMass_cons (A:Offspring) (k a:ℕ) (x:Row k):
    rowMass A (k+1) (Fin.cons a x)=A.p a*rowMass A k x:=by
  unfold rowMass; rw [Fin.prod_univ_succ]; simp

lemma rowExpect_cons (A:Offspring) (k:ℕ) (f:Row (k+1)→E):
    rowExpect A (k+1) f=∑' a,A.p a*rowExpect A k (fun x=>f (Fin.cons a x)):=by
  unfold rowExpect
  let e := Fin.consEquiv (fun _:Fin (k+1)=>ℕ)
  rw [←e.tsum_eq (fun x=>rowMass A (k+1) x*f x),ENNReal.tsum_prod']
  simp only [e,Fin.consEquiv_apply,rowMass_cons]
  congr 1; funext a
  rw [←ENNReal.tsum_mul_left]
  congr 1; funext x
  change rowMass A (k+1) (Fin.cons a x)*f (Fin.cons a x)=_
  rw [rowMass_cons,mul_assoc]

lemma rowMass_total (A:Offspring) (k:ℕ):rowExpect A k (fun _=>1)=1:=by
  induction k with
  | zero =>
    unfold rowExpect rowMass
    simp
  | succ k ih =>
    rw [rowExpect_cons]
    simp [ih,A.total]

lemma rowExpect_const (A:Offspring) (k:ℕ) (c:E):rowExpect A k (fun _=>c)=c:=by
  have h:∑' x,rowMass A k x=1:=by simpa [rowExpect] using rowMass_total A k
  unfold rowExpect
  rw [ENNReal.tsum_mul_right,h,one_mul]

lemma rowExpect_mono (A:Offspring) (k:ℕ) {f g:Row k→E} (h:∀ x,f x≤g x):
    rowExpect A k f≤rowExpect A k g:=
  ENNReal.tsum_le_tsum (fun x=>mul_le_mul' le_rfl (h x))

lemma rowExpect_add (A:Offspring) (k:ℕ) (f g:Row k→E):
    rowExpect A k (fun x=>f x+g x)=rowExpect A k f+rowExpect A k g:=by
  unfold rowExpect; simp_rw [mul_add]; rw [ENNReal.tsum_add]

lemma rowExpect_sum (A:Offspring) (k:ℕ) {ι:Type*} (s:Finset ι) (f:ι→Row k→E):
    rowExpect A k (fun x=>∑ i∈s,f i x)=∑ i∈s,rowExpect A k (f i):=by
  classical
  induction s using Finset.induction with
  | empty => simp [rowExpect]
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; rw [rowExpect_add,ih]

lemma rowProb_mono (A:Offspring) (k:ℕ) {P Q:Row k→Prop} (h:∀ x,P x→Q x):
    rowProb A k P≤rowProb A k Q:=by
  apply rowExpect_mono
  intro x; classical
  by_cases hp:P x
  · rw [ind_true hp,ind_true (h x hp)]
  · simp [ind_false hp]

lemma rowProb_le_one (A:Offspring) (k:ℕ) (P:Row k→Prop):rowProb A k P≤1:=by
  rw [←rowExpect_const A k 1]
  exact rowExpect_mono A k (ind_le_one P)

lemma rowProb_false (A:Offspring) (k:ℕ) (P:Row k→Prop) (h:∀ x,¬P x):
    rowProb A k P=0:=by
  unfold rowProb rowExpect
  simp [ind_false (h _)]

lemma rowProb_compl (A:Offspring) (k:ℕ) (P:Row k→Prop):
    rowProb A k P+rowProb A k (fun x=>¬P x)=1:=by
  unfold rowProb
  rw [←rowExpect_add]
  have he:(fun x=>ind P x+ind (fun a=>¬P a) x)=(fun _ : Row k=>1):=funext (ind_compl P)
  rw [he,rowMass_total]

lemma rowProb_single_le (A:Offspring) (k:ℕ) {P:Row k→Prop} (x:Row k) (hx:P x):
    rowMass A k x≤rowProb A k P:=by
  unfold rowProb rowExpect
  have h:rowMass A k x*ind P x≤∑' y,rowMass A k y*ind P y:=ENNReal.le_tsum x
  simpa [ind_true hx] using h

lemma rowMass_constant (A:Offspring) (k a:ℕ):
    rowMass A k (fun _=>a)=A.p a^k:=by
  simp [rowMass]

/-- All coordinate marginals of the actual finite product mass. -/
lemma row_coordinate (A:Offspring) (k:ℕ) (i:Fin k) (f:ℕ→E):
    rowExpect A k (fun x=>f (x i))=∑' n,A.p n*f n:=by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [rowExpect_cons]
      simp [rowExpect_const]
    · rw [rowExpect_cons]
      simp only [Fin.cons_succ]
      rw [show (fun a=>A.p a*rowExpect A k (fun x=>f (x j)))=
        (fun a=>A.p a*(∑' n,A.p n*f n)) by funext a; rw [ih j],
        ENNReal.tsum_mul_right,A.total,one_mul]

lemma row_union (A:Offspring) (k:ℕ) {ι:Type*} (s:Finset ι) (P:ι→Row k→Prop):
    rowProb A k (fun x=>∃ i∈s,P i x)≤∑ i∈s,rowProb A k (P i):=by
  unfold rowProb
  rw [←rowExpect_sum]
  apply rowExpect_mono
  intro x
  classical
  by_cases h:∃ i∈s,P i x
  · obtain ⟨i,hi,hP⟩:=h
    rw [ind_true ⟨i,hi,hP⟩]
    have hh:ind (P i) x≤∑ j∈s,ind (P j) x:=Finset.single_le_sum (f:=fun j=>ind (P j) x) (fun _ _=>zero_le) hi
    simpa [ind_true hP] using hh
  · have hz:ind (fun y=>∃ i∈s,P i y) x=0:=ind_false h
    rw [hz]; exact zero_le

def pop {k:ℕ} (x:Row k):ℕ:=∑ i:Fin k,x i

lemma pop_constant (k a:ℕ):pop (fun _ : Fin k=>a)=k*a:=by simp [pop]

/-- General transition with an additional measurable row condition.
The marking is on each actual reproduction row, not an arbitrary
independent reward variable. -/
def rowKernel (A:Offspring) (M:∀ k,Row k→Prop):Kernel:=
  fun k l=>rowProb A k (fun x=>pop x=l ∧ M k x)

def stepKernel (A:Offspring):Kernel:=rowKernel A (fun _ _=>True)

lemma rowKernel_eval (A:Offspring) (M:∀ k,Row k→Prop) (f:Weight) (k:ℕ):
    applyK (rowKernel A M) f k=rowExpect A k (fun x=>ind (M k) x*f (pop x)):=by
  classical
  unfold applyK rowKernel rowProb rowExpect
  simp_rw [←ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext x
  rw [tsum_eq_single (pop x)]
  · simp [ind,mul_assoc]
  · intro l hl; simp [ind,Ne.symm hl]

lemma step_eval (A:Offspring) (f:Weight) (k:ℕ):
    applyK (stepKernel A) f k=rowExpect A k (fun x=>f (pop x)):=by
  rw [stepKernel,rowKernel_eval]
  simp [ind]

lemma step_stochastic (A:Offspring):Stochastic (stepKernel A):=by
  intro k
  have h:=step_eval A (const 1) k
  simpa [applyK,const,rowMass_total] using h

lemma mark_le_step (A:Offspring) (M:∀ k,Row k→Prop) (k l:ℕ):
    rowKernel A M k l≤stepKernel A k l:=
  rowProb_mono A k (fun x h=>⟨h.1,trivial⟩)

lemma step_constant_lower (A:Offspring) (k a:ℕ):A.p a^k≤stepKernel A k (k*a):=by
  unfold stepKernel rowKernel
  have h:=rowProb_single_le A k (fun _=>a) (P:=fun x=>pop x=k*a ∧ True)
    ⟨pop_constant k a,trivial⟩
  simpa [rowMass_constant] using h

lemma bad_split_prob (A:Offspring) (B:ℕ→ℕ→Prop) (k:ℕ):
    applyK (restrictK (stepKernel A) B) (const 1) k=
      rowProb A k (fun x=>B k (pop x)):=by
  have he:applyK (restrictK (stepKernel A) B) (const 1) k=applyK (stepKernel A) (ind (B k)) k:=by
    simp [applyK,const,restrictK]
  rw [he,step_eval]
  rfl

/-- Mean above one forces some a≥2 with positive offspring probability. -/
lemma supercritical_atom (A:Offspring):∃ a:ℕ,2≤a ∧ 0<A.p a:=by
  by_contra! h
  have he:meanE A≤1:=by
    rw [←A.total]
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn:2≤n
    · have hz:A.p n=0:=le_antisymm (h n hn) zero_le
      simp [hz]
    · have hn1:n≤1:=by omega
      have hc:(n:E)≤1:=by exact_mod_cast hn1
      simpa using mul_le_mul' (le_refl (A.p n)) hc
  have hm:1<mean A:=A.supercritical
  have h' : mean A≤1:=by
    simpa [mean] using (ENNReal.toReal_mono (by simp : (1:E)≠⊤) he)
  exact (not_lt_of_ge h') hm

/-- A finite bounded truncation retains mean strictly above r. -/
def truncMean (A:Offspring) (L:ℕ):E:=∑' n,A.p n*((min n L : ℕ):E)

lemma trunc_finite (A:Offspring) (L:ℕ):truncMean A L≠⊤:=by
  have h:truncMean A L≤(L:E):=by
    rw [←one_mul (L:E),←A.total,←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun n=>mul_le_mul' le_rfl (Nat.cast_le.mpr (min_le_right n L)))
  exact ne_top_of_le_ne_top (by simp) h

lemma trunc_mean_large (A:Offspring) {r:ℝ} (hr:1<r) (hm:r<mean A):
    ∃ L:ℕ,0<L ∧ r<(truncMean A L).toReal:=by
  have hlt:ENNReal.ofReal r<meanE A:=by
    have he:ENNReal.ofReal (mean A)=meanE A:=ENNReal.ofReal_toReal A.finite_mean
    rw [←he]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one (lt_trans hr hm))).mpr hm
  unfold meanE at hlt
  rw [ENNReal.tsum_eq_iSup_nat] at hlt
  obtain ⟨L,hL⟩:=lt_iSup_iff.mp hlt
  have hL0:L≠0:=by
    intro h; subst L; simp at hL
  have hle:(∑ n∈Finset.range L,A.p n*(n:E))≤truncMean A L:=by
    have he:(∑ n∈Finset.range L,A.p n*(n:E))=
      ∑ n∈Finset.range L,A.p n*((min n L : ℕ):E):=by
      apply Finset.sum_congr rfl
      intro n hn
      rw [min_eq_left (Finset.mem_range.mp hn).le]
    rw [he]
    exact ENNReal.sum_le_tsum _
  refine ⟨L,Nat.pos_of_ne_zero hL0,?_⟩
  have h' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (trunc_finite A L)).mpr (lt_of_lt_of_le hL hle)
  simpa [ENNReal.toReal_ofReal (le_of_lt (lt_trans zero_lt_one hr))] using h'

#print axioms rowMass_total
#print axioms row_coordinate
#print axioms rowKernel_eval
#print axioms trunc_mean_large
end Branching
