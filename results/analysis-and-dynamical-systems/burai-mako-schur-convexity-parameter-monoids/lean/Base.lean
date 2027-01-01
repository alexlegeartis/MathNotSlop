import Mathlib.Data.Real.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set
namespace BM

abbrev Pair := ℝ × ℝ
def Sym (f : Pair → ℝ) : Prop := ∀ p : Pair, f (p.2,p.1)=f p

/-- Fixed-weight averaging map, exactly as in the 2016 question. -/
def mix (t : ℝ) (p : Pair) : Pair :=
  (t*p.1+(1-t)*p.2,(1-t)*p.1+t*p.2)

noncomputable def T (q : ℝ) (p : Pair) : Pair := mix ((1+q)/2) p
def weightSet (f : Pair → ℝ) : Set ℝ :=
  {t | t∈Icc 0 1 ∧ ∀ p, f (mix t p)≤f p}
def params (f : Pair → ℝ) : Set ℝ :=
  {q | q∈Icc 0 1 ∧ ∀ p, f (T q p)≤f p}

structure Monoid01 (M : Set ℝ) : Prop where
  subset : M⊆Icc 0 1
  one : (1:ℝ)∈M
  mul : ∀ q∈M, ∀ r∈M, q*r∈M

lemma T_one (p : Pair) : T 1 p=p := by
  rcases p with ⟨x,y⟩
  apply Prod.ext <;> simp [T,mix]
lemma T_mul (q r : ℝ) (p : Pair) : T q (T r p)=T (q*r) p := by
  rcases p with ⟨x,y⟩
  apply Prod.ext <;> simp [T,mix] <;> ring
lemma T_diff (q : ℝ) (p : Pair) : (T q p).1-(T q p).2=q*(p.1-p.2) := by
  simp [T,mix]; ring
lemma T_abs_diff {q : ℝ} (hq : 0≤q) (p : Pair) :
    |(T q p).1-(T q p).2|=q*|p.1-p.2| := by
  rw [T_diff,abs_mul,abs_of_nonneg hq]
theorem params_monoid (f : Pair → ℝ) : Monoid01 (params f) := by
  refine ⟨fun _ h=>h.1,⟨by norm_num,fun p=>by rw [T_one]⟩,?_⟩
  intro q hq r hr
  refine ⟨⟨mul_nonneg hq.1.1 hr.1.1,mul_le_one₀ hq.1.2 hr.1.1 hr.1.2⟩,?_⟩
  intro p
  rw [←T_mul]
  exact (hq.2 _).trans (hr.2 p)
lemma mix_of_nonneg {t : ℝ} (ht : 0≤2*t-1) (p : Pair) :
    T |2*t-1| p=mix t p := by
  rw [abs_of_nonneg ht]
  unfold T
  rw [show (1+(2*t-1))/2=t by ring]
lemma mix_of_neg {t : ℝ} (ht : 2*t-1≤0) (p : Pair) :
    T |2*t-1| p=((mix t p).2,(mix t p).1) := by
  rw [abs_of_nonpos ht]
  apply Prod.ext <;> simp [T,mix] <;> ring
lemma abs_weight {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : |2*t-1|∈Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _,abs_le.2 ⟨?_,?_⟩⟩ <;> linarith [ht.1,ht.2]
theorem weight_exact {f : Pair → ℝ} (hf : Sym f) {t : ℝ} :
    t∈weightSet f ↔ t∈Icc (0:ℝ) 1 ∧ |2*t-1|∈params f := by
  have E (p : Pair) : f (T |2*t-1| p)=f (mix t p) := by
    rcases le_total 0 (2*t-1) with h|h
    · rw [mix_of_nonneg h]
    · rw [mix_of_neg h]; exact hf _
  constructor
  · intro ht
    exact ⟨ht.1,⟨abs_weight ht.1,fun p => (E p).trans_le (ht.2 p)⟩⟩
  · intro ht
    exact ⟨ht.1,fun p=>(E p).symm.trans_le (ht.2.2 p)⟩
lemma continuous_T (p : Pair) : Continuous (fun q => T q p) := by
  unfold T mix
  fun_prop
theorem params_closed {f : Pair → ℝ} (hf : LowerSemicontinuous f) : IsClosed (params f) := by
  have E : params f=Icc 0 1 ∩ ⋂ p : Pair, {q | f (T q p)≤f p} := by
    ext q
    simp [params]
  rw [E]
  exact isClosed_Icc.inter (isClosed_iInter fun p => (hf.comp (continuous_T p)).isClosed_preimage (f p))

/-- Radial profiles provide symmetric realizations. -/
def radial (g : ℝ → ℝ) (p : Pair) : ℝ := g |p.1-p.2|
lemma radial_sym (g : ℝ→ℝ) : Sym (radial g) := by
  intro p
  unfold radial
  rw [abs_sub_comm]
lemma radial_realize {M : Set ℝ} (hM : Monoid01 M) {g : ℝ→ℝ}
    (hmono : ∀ q∈M, ∀ r≥0, g (q*r)≤g r) (h1 : g 1=0)
    (hpos : ∀ q∈Icc (0:ℝ) 1, q∉M → 0<g q) :
    params (radial g)=M := by
  apply Subset.antisymm
  · intro q hq
    by_contra hnot
    have H := hq.2 ((1:ℝ),0)
    unfold radial at H
    rw [T_abs_diff hq.1.1] at H
    norm_num at H
    rw [h1] at H
    exact (not_lt_of_ge H) (hpos q hq.1 hnot)
  · intro q hq
    refine ⟨hM.subset hq,fun p =>?_⟩
    unfold radial
    rw [T_abs_diff (hM.subset hq).1]
    exact hmono q hq _ (abs_nonneg _)

noncomputable def bad (M : Set ℝ) (r : ℝ) : ℝ := by
  classical
  exact if r∈M then 0 else 1

lemma bad_bounded (M : Set ℝ) (r : ℝ) : bad M r∈Icc (0:ℝ) 1 := by
  classical
  unfold bad
  split_ifs <;> norm_num
theorem arbitrary_realization {M : Set ℝ} (hM : Monoid01 M) :
    ∃ f : Pair→ℝ, Sym f ∧ (∀ p, f p∈Icc (0:ℝ) 1) ∧ params f=M := by
  classical
  refine ⟨radial (bad M),radial_sym _,fun p=>bad_bounded M _,radial_realize hM ?_ ?_ ?_⟩
  · intro q hq r hr
    by_cases h : r∈M
    · have h' := hM.mul q hq r h
      simp [bad,h,h']
    · simp [bad,h]
      split_ifs <;> norm_num
  · simp [bad,hM.one]
  · intro q _ hq
    simp [bad,hq]

theorem arbitrary_classification (M : Set ℝ) :
    Monoid01 M ↔ ∃ f : Pair→ℝ, Sym f ∧ (∀ p, f p∈Icc (0:ℝ) 1) ∧ params f=M := by
  constructor
  · exact arbitrary_realization
  · rintro ⟨f,_,_,rfl⟩
    exact params_monoid f
end BM
