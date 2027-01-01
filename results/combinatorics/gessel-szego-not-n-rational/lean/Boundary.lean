import Expr
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
open MvPolynomial Finset Set
open scoped BigOperators Classical
namespace GS
namespace Expr
variable {σ : Type*}
lemma continuous_atRad (w : σ→ℝ) (p : MvPolynomial σ ℝ) :
    Continuous (fun t=>atRad w t p) := by
  exact (MvPolynomial.continuous_eval (p:=p)).comp
    (continuous_pi fun i=>continuous_id.mul continuous_const)
lemma continuous_N (e : Expr σ) (w : σ→ℝ) : Continuous (e.N w) := continuous_atRad w _
lemma continuous_D (e : Expr σ) (w : σ→ℝ) : Continuous (e.D w) := continuous_atRad w _

lemma to_boundary {f g : ℝ→ℝ} {a s : ℝ} (has : a<s)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t∈Ico a s,f t≤g t) : f s≤g s := by
  have H := closure_minimal h (isClosed_le hf hg)
  apply H
  rw [closure_Ico has.ne]
  exact ⟨has.le,le_rfl⟩

theorem bounded_boundary (e : Expr σ) (w : σ→ℝ) (hw : ∀ i,0 < w i)
    {a s B : ℝ} (ha : 0<a) (has : a<s)
    (hGood : ∀ t∈Ico a s,e.Good w t)
    (hbound : ∀ t∈Ico a s,e.val w t≤B) :
    e.Good w s ∧ 0<e.N w s := by
  have hs:=ha.trans has
  induction e generalizing B with
  | const c hc => exact ⟨good_const c hc w s,by simpa using hc⟩
  | var i => exact ⟨good_var i w s,by simpa using mul_pos hs (hw i)⟩
  | add e f he hf =>
    have hE t (ht:t∈Ico a s):= ((good_add_iff _ _ _ _).mp (hGood t ht)).1
    have hF t (ht:t∈Ico a s):= ((good_add_iff _ _ _ _).mp (hGood t ht)).2
    have E:=he hE (B:=B) (by
      intro t ht
      have H:=hbound t ht
      rw [val_add (hE t ht) (hF t ht)] at H
      linarith [val_pos (ha.trans_le ht.1) hw (hF t ht)])
    have F:=hf hF (B:=B) (by
      intro t ht
      have H:=hbound t ht
      rw [val_add (hE t ht) (hF t ht)] at H
      linarith [val_pos (ha.trans_le ht.1) hw (hE t ht)])
    exact ⟨(good_add_iff _ _ _ _).mpr ⟨E.1,F.1⟩,by
      rw [N_add]; exact add_pos (mul_pos E.2 F.1.dpos) (mul_pos F.2 E.1.dpos)⟩
  | mul e f he hf =>
    have hE t (ht:t∈Ico a s):= ((good_mul_iff _ _ _ _).mp (hGood t ht)).1
    have hF t (ht:t∈Ico a s):= ((good_mul_iff _ _ _ _).mp (hGood t ht)).2
    have hAa : a∈Ico a s := ⟨le_rfl,has⟩
    have E:=he hE (B:=B/f.val w a) (by
      intro t ht
      apply (le_div_iff₀ (val_pos ha hw (hF a hAa))).mpr
      have H:=hbound t ht
      rw [val_mul] at H
      exact (mul_le_mul_of_nonneg_left (val_mono hw ha ht.1 (hF a hAa) (hF t ht))
        (val_pos (ha.trans_le ht.1) hw (hE t ht)).le).trans H)
    have F:=hf hF (B:=B/e.val w a) (by
      intro t ht
      apply (le_div_iff₀ (val_pos ha hw (hE a hAa))).mpr
      have H:=hbound t ht
      rw [val_mul,mul_comm (e.val w t)] at H
      exact (mul_le_mul_of_nonneg_left (val_mono hw ha ht.1 (hE a hAa) (hE t ht))
        (val_pos (ha.trans_le ht.1) hw (hF t ht)).le).trans H)
    exact ⟨(good_mul_iff _ _ _ _).mpr ⟨E.1,F.1⟩,by rw [N_mul]; exact mul_pos E.2 F.2⟩
  | star e he =>
    have hE t (ht:t∈Ico a s):= ((good_star_iff _ _ _).mp (hGood t ht)).1
    have E:=he hE (B:=1) (fun t ht=>(star_child_lt_one (hGood t ht)).le)
    have hD : 0≤(star e).D w s :=
      to_boundary has continuous_const (continuous_D _ _) (fun t ht=>(hGood t ht).dpos.le)
    have hN : 0<(star e).N w s := by rw [N_star]; exact E.1.dpos
    have hND : (star e).N w s≤B*(star e).D w s := by
      apply to_boundary has (continuous_N _ _) (continuous_const.mul (continuous_D _ _))
      intro t ht
      exact (div_le_iff₀ (hGood t ht).dpos).mp (hbound t ht)
    have hsD : 0<(star e).D w s := by
      by_contra! h
      have H : (star e).D w s=0 := le_antisymm h hD
      rw [H,mul_zero] at hND
      linarith
    have hlt : e.N w s < e.D w s := by rw [D_star] at hsD; linarith
    exact ⟨(good_star_iff _ _ _).mpr ⟨E.1,hlt⟩,hN⟩

/-- Boundedness at any interior point from the left on good points. -/
def InteriorBound (e : Expr σ) (w : σ→ℝ) (R : ℝ) : Prop :=
  ∀ s∈Ioo 0 R, ∃ a∈Ioo 0 s, ∃ B, ∀ t∈Ico a s,e.Good w t→e.val w t≤B

/-- A first failure of positivity is impossible if the whole expression stays bounded. -/
theorem good_before (e : Expr σ) (he : e.Proper) (w : σ→ℝ) (hw : ∀ i,0<w i)
    (R : ℝ) (hB : e.InteriorBound w R) : ∀ r∈Ioo 0 R,e.Good w r := by
  intro r hr
  by_contra hbad
  let S : Set ℝ := Icc 0 r ∩ ⋃ p∈e.denoms,{t | atRad w t p≤0}
  have hClosed : IsClosed S := by
    refine isClosed_Icc.inter (isClosed_biUnion_finset fun p hp=>?_)
    exact isClosed_le (continuous_atRad w p) continuous_const
  have hCompact : IsCompact S := isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  have hMem t : t∈S ↔ t∈Icc 0 r ∧ ¬e.Good w t := by simp [S,Good,not_lt]
  have hNonempty : S.Nonempty := ⟨r,(hMem r).mpr ⟨⟨hr.1.le,le_rfl⟩,hbad⟩⟩
  obtain ⟨s,hs,hmin⟩:=hCompact.exists_isMinOn hNonempty (f:=id) continuous_id.continuousOn
  have hS := (hMem s).mp hs
  have hspos : 0<s := by
    by_contra! H
    have H' : s=0 := le_antisymm H hS.1.1
    exact hS.2 (H' ▸ (origin_good e he w).1)
  have hsR:=hS.1.2.trans_lt hr.2
  obtain ⟨a,ha,B,HB⟩:=hB s ⟨hspos,hsR⟩
  have hG t (ht:t∈Ico a s):e.Good w t := by
    by_contra H
    have hts : t∈S := (hMem t).mpr ⟨⟨ha.1.le.trans ht.1,ht.2.le.trans hS.1.2⟩,H⟩
    exact (not_le_of_gt ht.2) (hmin hts)
  exact hS.2 (bounded_boundary e w hw ha.1 ha.2 hG (fun t ht=>HB t ht (hG t ht))).1

lemma bound_of_fraction (e : Expr σ) (w : σ→ℝ) (R : ℝ)
    (P Q : MvPolynomial σ ℝ) (hId : Q*e.num=P*e.den)
    (hQ : ∀ t∈Ioo 0 R,0<atRad w t Q) :
    e.InteriorBound w R := by
  intro s hs
  have hqs:=hQ s hs
  let f : ℝ→ℝ := fun t=>atRad w t P / atRad w t Q
  have hc : ContinuousAt f s :=
    (continuous_atRad w P).continuousAt.div (continuous_atRad w Q).continuousAt hqs.ne'
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let a := s-min (s/2) (δ/2)
  have hm : 0<min (s/2) (δ/2) := lt_min (half_pos hs.1) (half_pos hδ)
  have ha : a∈Ioo 0 s := ⟨by dsimp [a]; linarith [min_le_left (s/2) (δ/2),hs.1],by dsimp [a]; linarith⟩
  refine ⟨a,ha,f s+1,?_⟩
  intro t ht hgood
  have htR : t∈Ioo 0 R := ⟨ha.1.trans_le ht.1,ht.2.trans hs.2⟩
  have hd : dist t s<δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    dsimp [a] at ht
    linarith [ht.1,min_le_right (s/2) (δ/2)]
  have Hb:=Hδ hd
  rw [Real.dist_eq] at Hb
  have H : e.val w t=f t := by
    have H:=congrArg (atRad w t) hId
    change atRad w t (Q*e.num)=atRad w t (P*e.den) at H
    change (eval (fun i=>t*w i)) (Q*e.num)=(eval (fun i=>t*w i)) (P*e.den) at H
    rw [map_mul,map_mul] at H
    unfold val f N D
    exact (div_eq_div_iff hgood.dpos.ne' (hQ t htR).ne').mpr (by simpa only [atRad,D,N,mul_comm] using H)
  rw [H]
  linarith [(abs_lt.mp Hb).2]
#print axioms bounded_boundary
#print axioms good_before
#print axioms bound_of_fraction
end Expr
end GS
