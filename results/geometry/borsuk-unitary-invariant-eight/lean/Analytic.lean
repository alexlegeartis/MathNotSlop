import Axis
import Covers
open Set
open scoped BigOperators
namespace Borsuk8

theorem bank_cont (j k : I) : Continuous (fun p : ℝ×Vec => bank p.1 p.2 j k) := by
  fin_cases k
  · change Continuous (fun p : ℝ×Vec => bank p.1 p.2 j 0)
    simp only [bank,phase0,pairZ]
    fun_prop
  · change Continuous (fun p : ℝ×Vec => bank p.1 p.2 j 1)
    simp only [bank,phase1,pairZ]
    fun_prop
  · change Continuous (fun p : ℝ×Vec => bank p.1 p.2 j 2)
    simp only [bank,phase2,pairZ]
    fun_prop

def BadAway : Set (ℝ × Vec) :=
  {p | p.1 ∈ Icc (1:ℝ) 2 ∧ unit p.2 ∧
    (∀ i : I, 1/10 ≤ ‖p.2 (nxt i)‖+‖p.2 (nxt2 i)‖) ∧
    (∀ j k : I, bank p.1 p.2 j k ≤ (1+p.1^2)/2)}

theorem badAway_closed : IsClosed BadAway := by
  have ha : IsClosed {p : ℝ×Vec | p.1 ∈ Icc (1:ℝ) 2} := isClosed_Icc.preimage continuous_fst
  have hb : IsClosed {p : ℝ×Vec | unit p.2} := unit_closed.preimage continuous_snd
  have hc : IsClosed {p : ℝ×Vec | ∀ i : I, 1/10 ≤ ‖p.2 (nxt i)‖+‖p.2 (nxt2 i)‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
  have hd : IsClosed {p : ℝ×Vec | ∀ j k : I, bank p.1 p.2 j k ≤ (1+p.1^2)/2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun j => isClosed_iInter (fun k => isClosed_le (bank_cont j k) (by fun_prop)))
  exact ha.inter (hb.inter (hc.inter hd))

theorem badAway_compact : IsCompact BadAway :=
  (isCompact_Icc.prod unit_compact).of_isClosed_subset badAway_closed (fun _p hp => ⟨hp.1,hp.2.1⟩)

theorem one_not_badAway : (1:ℝ) ∉ Prod.fst '' BadAway := by
  rintro ⟨⟨r,u⟩,hp,he⟩
  change r=1 at he
  subst r
  have h : Bad 1 u := ⟨hp.2.1,hp.2.2.2⟩
  obtain ⟨i,hi,hj⟩ := bad_one_axis h
  have hn := hp.2.2.1 i
  change (1/10:ℝ)≤‖u (nxt i)‖+‖u (nxt2 i)‖ at hn
  rw [hi,hj] at hn
  norm_num at hn

theorem gap_right {S : Set ℝ} (hS : IsClosed S) {a b : ℝ} (ha : a ∉ S) (hab : a<b) :
    ∃ r : ℝ, a<r ∧ r<b ∧ r∉S := by
  have hO := hS.isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO a ha
  let δ := min (ε/2) ((b-a)/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ≤ε/2 := min_le_left _ _
  have hδ2 : δ≤(b-a)/2 := min_le_right _ _
  refine ⟨a+δ,by linarith,by linarith,?_⟩
  have e : a+δ ∈ Metric.ball a ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    have h : a+δ-a=δ := by ring
    rw [h,abs_of_pos hδ]
    linarith
  exact hball e

theorem bank_strict_exists :
    ∃ r : ℝ, 1<r ∧ r<2 ∧ ∀ u, unit u → ∃ j k : I, (1+r^2)/2 < bank r u j k := by
  have hS : IsClosed (Prod.fst '' BadAway) := (badAway_compact.image continuous_fst).isClosed
  obtain ⟨r,hr,hr2,hnot⟩ := gap_right hS one_not_badAway (by norm_num : (1:ℝ)<2)
  refine ⟨r,hr,hr2,?_⟩
  intro u hu
  by_contra! h
  have hb : Bad r u := ⟨hu,h⟩
  have hn : ∀ i : I, 1/10≤‖u (nxt i)‖+‖u (nxt2 i)‖ := by
    intro i
    exact le_of_not_gt (no_near_bad hr hr2.le hb i)
  apply hnot
  exact ⟨(r,u),⟨⟨hr.le,hr2.le⟩,hu,hn,h⟩,rfl⟩

noncomputable def center (r : ℝ) (j k : I) : Vec :=
  fun i => (if i=j then 1 else if i=nxt j then (r:ℂ)*root k else 0)/
    ((Real.sqrt (1+r^2):ℝ):ℂ)

theorem center_denom (r : ℝ) :
    Complex.normSq ((Real.sqrt (1+r^2):ℝ):ℂ) = 1+r^2 := by
  rw [Complex.normSq_ofReal, ← pow_two,Real.sq_sqrt (by positivity)]

theorem center_unit (r : ℝ) (j k : I) : unit (center r j k) := by
  have hn : (1+r^2:ℝ)≠0 := by positivity
  have hsum : (1/(1+r^2)+r^2/(1+r^2):ℝ)=1 := by field_simp
  have hnorm : Complex.normSq ((r:ℂ)*root k) = r^2 := by
    rw [Complex.normSq_mul,root_norm,Complex.normSq_ofReal,mul_one]; ring
  have hentry (i : I) : Complex.normSq (center r j k i) =
      (if i=j then 1 else if i=nxt j then r^2 else 0)/(1+r^2) := by
    rw [center,Complex.normSq_div,center_denom]
    split_ifs <;> simp [hnorm]
  unfold unit ns
  simp_rw [hentry]
  fin_cases j
  · change (∑ i : I, (if i=0 then 1 else if i=nxt 0 then r^2 else 0)/(1+r^2))=1
    simpa [Fin.sum_univ_three,nxt0,show (2:I)≠0 by decide,show (2:I)≠1 by decide] using hsum
  · change (∑ i : I, (if i=1 then 1 else if i=nxt 1 then r^2 else 0)/(1+r^2))=1
    simpa [Fin.sum_univ_three,nxt1,show (0:I)≠2 by decide,show (2:I)≠1 by decide,add_comm] using hsum
  · change (∑ i : I, (if i=2 then 1 else if i=nxt 2 then r^2 else 0)/(1+r^2))=1
    simpa [Fin.sum_univ_three,nxt2_eq,show (0:I)≠2 by decide,show (1:I)≠2 by decide,add_comm] using hsum

theorem center_ip (r : ℝ) (u : Vec) (j k : I) :
    ip u (center r j k) =
      (u j+(r:ℂ)*u (nxt j)*star (root k))/((Real.sqrt (1+r^2):ℝ):ℂ) := by
  fin_cases j
  · change ip u (center r 0 k) = _
    simp [ip,center,nxt0,Fin.sum_univ_three,show (2:I)≠0 by decide,show (2:I)≠1 by decide,
      div_eq_mul_inv]
    ring
  · change ip u (center r 1 k) = _
    simp [ip,center,nxt1,Fin.sum_univ_three,show (0:I)≠2 by decide,show (2:I)≠1 by decide,
      div_eq_mul_inv]
    ring
  · change ip u (center r 2 k) = _
    simp [ip,center,nxt2_eq,Fin.sum_univ_three,show (0:I)≠2 by decide,show (1:I)≠2 by decide,
      div_eq_mul_inv]
    ring

theorem center_ov (r : ℝ) (u : Vec) (j k : I) :
    ov u (center r j k) = bank r u j k /(1+r^2) := by
  unfold ov
  rw [center_ip,Complex.normSq_div,center_denom,bank_normsq]

theorem center_strict (r : ℝ) (u : Vec) (j k : I) (h : (1+r^2)/2 < bank r u j k) :
    1/2 < ov u (center r j k) := by
  rw [center_ov,lt_div_iff₀ (by positivity)]
  linarith

def BadThreshold (r : ℝ) : Set (ℝ×Vec) :=
  {p | p.1 ∈ Icc (1/2:ℝ) 1 ∧ unit p.2 ∧
    ∀ j k : I, ov p.2 (center r j k) ≤ p.1}

theorem threshold_closed (r : ℝ) : IsClosed (BadThreshold r) := by
  have h0 : IsClosed {p : ℝ×Vec | p.1 ∈ Icc (1/2:ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h1 : IsClosed {p : ℝ×Vec | unit p.2} := unit_closed.preimage continuous_snd
  have h2 : IsClosed {p : ℝ×Vec | ∀ j k : I, ov p.2 (center r j k) ≤ p.1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun j => isClosed_iInter (fun k =>
      isClosed_le (ov_cont.comp (continuous_snd.prodMk continuous_const)) continuous_fst))
  exact h0.inter (h1.inter h2)

theorem threshold_compact (r : ℝ) : IsCompact (BadThreshold r) :=
  (isCompact_Icc.prod unit_compact).of_isClosed_subset (threshold_closed r) (fun _p hp => ⟨hp.1,hp.2.1⟩)

def bankJ (i : Fin 9) : I := ⟨i.val/3,by omega⟩
def bankK (i : Fin 9) : I := ⟨i.val%3,by omega⟩
def index (j k : I) : Fin 9 := ⟨j.val*3+k.val,by omega⟩

theorem bankJ_index (j k : I) : bankJ (index j k)=j := by
  apply Fin.ext
  unfold bankJ index
  simp
  omega

theorem bankK_index (j k : I) : bankK (index j k)=k := by
  apply Fin.ext
  unfold bankK index
  simp

theorem analytic_nine_caps : ∃ T : ℝ, 1/2<T ∧ T<1 ∧ NineCaps T := by
  obtain ⟨r,hr,hr2,hbank⟩ := bank_strict_exists
  have hS : IsClosed (Prod.fst '' BadThreshold r) :=
    ((threshold_compact r).image continuous_fst).isClosed
  have hnot : (1/2:ℝ) ∉ Prod.fst '' BadThreshold r := by
    rintro ⟨⟨t,u⟩,hp,ht⟩
    change t=1/2 at ht
    subst t
    obtain ⟨j,k,hjk⟩ := hbank u hp.2.1
    have hl := center_strict r u j k hjk
    have hle := hp.2.2 j k
    exact not_lt_of_ge hle hl
  obtain ⟨T,hT,hT1,hno⟩ := gap_right hS hnot (by norm_num : (1/2:ℝ)<1)
  refine ⟨T,hT,hT1,fun i => center r (bankJ i) (bankK i),?_,?_⟩
  · intro i
    exact center_unit r _ _
  · intro u hu
    have hh : ∃ j k : I, T<ov u (center r j k) := by
      by_contra! hn
      exact hno ⟨(T,u),⟨⟨hT.le,hT1.le⟩,hu,hn⟩,rfl⟩
    obtain ⟨j,k,hjk⟩ := hh
    refine ⟨index j k,hu,?_⟩
    simpa [bankJ_index,bankK_index] using hjk.le

end Borsuk8
