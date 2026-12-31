import Moments

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped ENNReal BigOperators
namespace Branching

def prefSet (k h:ℕ):Finset (Fin k):=Finset.univ.filter (fun i=>i.val<h)

def partSum {k:ℕ} (f:ℕ→ℝ) (x:Row k) (h:ℕ):ℝ:=
  ∑ i∈prefSet k h,f (x i)

def MaxEvent {k:ℕ} (f:ℕ→ℝ) (t:ℝ) (x:Row k):Prop:=
  ∃ h:ℕ,0<h ∧ h≤k ∧ t < |partSum f x h|

def BadRow (A:Offspring) (ε:ℝ) (k:ℕ) (x:Row k):Prop:=
  0<k ∧ MaxEvent (Y A) (ε*(k:ℝ)) x

def g (A:Offspring) (ε:ℝ) (k:ℕ):E:=rowProb A k (BadRow A ε k)

lemma g_zero (A:Offspring) (ε:ℝ):g A ε 0=0:=rowProb_false A 0 _ (fun _ h=>lt_irrefl 0 h.1)

def nonnegMean (A:Offspring) (f:ℕ→ℝ):ℝ:=
  (∑' n,A.p n*ENNReal.ofReal (f n)).toReal

def secondMoment (A:Offspring) (f:ℕ→ℝ):E:=∑' n,A.p n*ENNReal.ofReal ((f n)^2)

/-- Two classical finite iid concentration results, stated on the actual
finite row law with arbitrary bounded transforms, not on branching
processes, geometric intervals, occupation, or complete convergence.

The Hoeffding bound is the standard bounded-variables one-sided
inequality. The Kolmogorov bound is the maximal inequality for centered
bounded iid variables at threshold εk/2, using variance ≤ second moment. -/
structure IIDFacts (A:Offspring):Prop where
  hoeffding : ∀ f:ℕ→ℝ,∀ L r:ℝ,0<L→(∀ x,0≤f x ∧ f x≤L)→ r < nonnegMean A f→
    ∀ k:ℕ,0<k→
    rowProb A k (fun x=> (∑ i:Fin k,f (x i))<r*(k:ℝ))≤
      (ENNReal.ofReal (Real.exp (-2*(nonnegMean A f-r)^2/L^2)))^k
  kolmogorov : ∀ f:ℕ→ℝ,∀ L ε:ℝ,(∀ x,|f x|≤L)→0<ε→
    ∀ k:ℕ,0<k→
    rowProb A k (MaxEvent (fun x=>f x-realExpect A f) (ε*(k:ℝ)/2))≤
      ENNReal.ofReal (4/(ε^2*(k:ℝ)))*secondMoment A f

/-- The lower growth deviation is exponentially small by bounded
truncation retaining mean >r and finite iid Hoeffding. -/
theorem growth_lower (A:Offspring) (H:IIDFacts A) :
    ∃ r:ℝ,1<r ∧ r<2 ∧
      ∃ q:E,0<q ∧ q<1 ∧ ∀ k:ℕ,0<k→badProb (stepKernel A) r k≤q^k:=by
  let r:ℝ:=(1+min (mean A) 2)/2
  have hmin:1<min (mean A) 2:=lt_min A.supercritical (by norm_num)
  have hr:1<r:=by dsimp [r]; linarith
  have hr2:r<2:=by dsimp [r]; linarith [min_le_right (mean A) (2:ℝ)]
  have hrm:r<mean A:=by dsimp [r]; linarith [min_le_left (mean A) (2:ℝ)]
  obtain ⟨L,hL,hLm⟩:=trunc_mean_large A hr hrm
  let f:ℕ→ℝ:=fun n=>((min n L:ℕ):ℝ)
  have hf:nonnegMean A f=(truncMean A L).toReal:=by
    unfold nonnegMean truncMean
    congr 1
    apply tsum_congr
    intro n
    simp only [f,ENNReal.ofReal_natCast]
  let q:E:=ENNReal.ofReal (Real.exp (-2*(nonnegMean A f-r)^2/(L:ℝ)^2))
  have hpos:0<(L:ℝ):=by exact_mod_cast hL
  have hν:0<nonnegMean A f-r:=sub_pos.mpr (by rwa [hf])
  have hExponent:-2*(nonnegMean A f-r)^2/(L:ℝ)^2<0:=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hν 2)) (pow_pos hpos 2)
  refine ⟨r,hr,hr2,q,ENNReal.ofReal_pos.mpr (Real.exp_pos _),?_,?_⟩
  · unfold q
    rw [←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact (Real.exp_lt_one_iff.mpr hExponent)
  · intro k hk
    unfold badProb badK
    rw [bad_split_prob]
    refine (rowProb_mono A k ?_).trans (H.hoeffding f (L:ℝ) r hpos ?_ (by rwa [hf]) k hk)
    · intro x hx
      have hsum:(∑ i:Fin k,f (x i))≤(pop x:ℝ):=by
        unfold pop
        simp only [Nat.cast_sum]
        apply Finset.sum_le_sum
        intro i _
        change ((min (x i) L : ℕ):ℝ)≤(x i:ℝ)
        exact_mod_cast min_le_left (x i) L
      exact hsum.trans_lt (lt_of_not_ge hx)
    · intro n
      refine ⟨Nat.cast_nonneg _,?_⟩
      change ((min n L:ℕ):ℝ)≤(L:ℝ)
      exact_mod_cast min_le_right n L

lemma rowProb_or (A:Offspring) (k:ℕ) (P Q:Row k→Prop):
    rowProb A k (fun x=>P x ∨ Q x)≤rowProb A k P+rowProb A k Q:=by
  unfold rowProb
  rw [←rowExpect_add]
  apply rowExpect_mono
  intro x
  classical
  by_cases hp:P x <;> by_cases hq:Q x <;> simp [ind,hp,hq]

def tailMass (A:Offspring) (r:ℝ) (j:ℕ):E:=∑' n,A.p n*ind (fun n=>r^j<V A n) n
def clippedMoment (A:Offspring) (r:ℝ) (j:ℕ):E:=
  ∑' n,A.p n*((ENNReal.ofReal (V A n))^2*ind (fun n=>V A n≤r^j) n)

lemma second_cut (A:Offspring) (r:ℝ) (j:ℕ):
    secondMoment A (cutY A r j)=clippedMoment A r j:=by
  unfold secondMoment clippedMoment
  apply tsum_congr
  intro n
  congr 1
  classical
  by_cases h:V A n≤r^j
  · rw [ind_true (P:=fun n=>V A n≤r^j) h,mul_one]
    simp only [cutY,if_pos h]
    unfold V
    rw [←ENNReal.ofReal_pow (abs_nonneg _) 2]
    simp [V,sq_abs]
  · simp [cutY,ind,h]

lemma prefix_sub (k:ℕ) (f:ℕ→ℝ) (μ:ℝ) (x:Row k) (h:ℕ):
    partSum (fun n=>f n-μ) x h=partSum f x h-((prefSet k h).card:ℝ)*μ:=by
  unfold partSum
  rw [Finset.sum_sub_distrib,Finset.sum_const]
  simp [nsmul_eq_mul]

/-- If no sampled offspring exceeds the cutoff, its old and truncated
partial sums coincide. The centering correction costs at most εk/2.
This checks the essential uniform-in-row-length deviation inclusion. -/
lemma bad_inclusion (A:Offspring) {r ε:ℝ} (j k:ℕ) (hε:0<ε)
    (hμ:|muCut A r j|≤ε/2) (x:Row k) (hb:BadRow A ε k x):
    (∃ i:Fin k,r^j<V A (x i)) ∨
      MaxEvent (fun n=>cutY A r j n-muCut A r j) (ε*(k:ℝ)/2) x:=by
  classical
  by_cases hbig:∃ i:Fin k,r^j<V A (x i)
  · exact Or.inl hbig
  · right
    obtain ⟨hk,h,hpos,hk',hh⟩:=hb
    have hp:partSum (Y A) x h=partSum (cutY A r j) x h:=by
      unfold partSum
      apply Finset.sum_congr rfl
      intro i hi
      have hsmall:V A (x i)≤r^j:=le_of_not_gt (fun h=>hbig ⟨i,h⟩)
      simp [cutY,hsmall]
    have hc:(prefSet k h).card≤k:=by
      have he:prefSet k h⊆Finset.univ:=Finset.subset_univ _
      simpa using Finset.card_le_card he
    have hcr:((prefSet k h).card:ℝ)≤(k:ℝ):=by exact_mod_cast hc
    have hcen:|(((prefSet k h).card:ℝ)*muCut A r j)|≤ε*(k:ℝ)/2:=by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have he:=mul_le_mul hcr hμ (abs_nonneg _) (Nat.cast_nonneg (α:=ℝ) k)
      linarith
    refine ⟨h,hpos,hk',?_⟩
    rw [prefix_sub]
    have he:|partSum (cutY A r j) x h|≤
      |partSum (cutY A r j) x h-((prefSet k h).card:ℝ)*muCut A r j|+
      |((prefSet k h).card:ℝ)*muCut A r j|:=by
      have h:=abs_add_le (partSum (cutY A r j) x h-((prefSet k h).card:ℝ)*muCut A r j)
        (((prefSet k h).card:ℝ)*muCut A r j)
      simpa using h
    rw [hp] at hh
    linarith

lemma tail_union_bound (A:Offspring) (r:ℝ) (j k:ℕ):
    rowProb A k (fun x=>∃ i:Fin k,r^j<V A (x i))≤(k:E)*tailMass A r j:=by
  have h:=row_union A k Finset.univ (fun i:Fin k=>fun x=>r^j<V A (x i))
  simp only [Finset.mem_univ,true_and] at h
  have he:∀ i:Fin k,rowProb A k (fun x=>r^j<V A (x i))=tailMass A r j:=by
    intro i
    exact row_coordinate A k i (ind (fun n=>r^j<V A n))
  simp_rw [he] at h
  simpa [nsmul_eq_mul] using h

/-- The uniform row-length deviation estimate before grouping into
multiplicative intervals. -/
theorem row_cut_bound (A:Offspring) (H:IIDFacts A) {r ε:ℝ} (hr:1<r) (hε:0<ε)
    (j k:ℕ) (hk:0<k) (hμ:|muCut A r j|≤ε/2):
    g A ε k≤(k:E)*tailMass A r j+
      ENNReal.ofReal (4/(ε^2*(k:ℝ)))*clippedMoment A r j:=by
  unfold g
  refine (rowProb_mono A k (bad_inclusion A j k hε hμ)).trans ?_
  refine (rowProb_or A k _ _).trans (add_le_add (tail_union_bound A r j k) ?_)
  rw [←second_cut]
  exact H.kolmogorov (cutY A r j) (r^j) ε (cut_abs_le A hr j) hε k hk

#print axioms growth_lower
#print axioms row_cut_bound
end Branching
