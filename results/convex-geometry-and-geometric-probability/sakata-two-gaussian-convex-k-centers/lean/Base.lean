import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Sakata
open Set MeasureTheory Real
noncomputable section

abbrev X (n : ℕ) := ℝ × (ℝ × (ℝ × (Fin n → ℝ)))
def sq {n : ℕ} (x : X n) : ℝ := x.1^2+x.2.1^2+x.2.2.1^2+∑ i, (x.2.2.2 i)^2
def axis (n : ℕ) (s : ℝ) : X n := (s,0,0,0)
def flip {n : ℕ} (x : X n) : X n := (x.1,-x.2.1,-x.2.2.1,-x.2.2.2)
def f (t : ℝ) : ℝ := 1-t/4
def p (t : ℝ) : ℝ := t*f t
def G (ρ t : ℝ) : ℝ := exp (-t^2/(2*ρ^2))
def g {n : ℕ} (ρ : ℝ) (x u : X n) : ℝ := exp (-sq (x-u)/(2*ρ^2))
def potential {n : ℕ} (K : Set (X n)) (ρ : ℝ) (x : X n) : ℝ := ∫ u in K, g ρ x u

def Body {n : ℕ} (K : Set (X n)) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def Sym {n : ℕ} (K : Set (X n)) : Prop := ∀ x, flip x∈K ↔ x∈K
def Slab {n : ℕ} (K : Set (X n)) : Prop := ∀ x∈K, x.1∈Icc (0:ℝ) 1

def wedge (n : ℕ) (w η : ℝ) : Set (X n) :=
  {x | x.1∈Icc (0:ℝ) 1 ∧ |x.2.1|≤w*x.1 ∧ |x.2.2.1|≤η*f x.1 ∧ ∀ i, |x.2.2.2 i|≤η}

lemma sq_nonneg {n:ℕ} (x:X n) : 0≤sq x := by unfold sq; positivity
lemma sq_cont {n:ℕ} : Continuous (sq (n:=n)) := by unfold sq; fun_prop
lemma sq_flip {n:ℕ} (x:X n) : sq (flip x)=sq x := by simp [sq,flip]
lemma flip_sub {n:ℕ} (x y:X n) : flip (x-y)=flip x-flip y := by
  ext <;> simp [flip,neg_sub] <;> ring
@[simp] lemma flip_flip {n:ℕ} (x:X n) : flip (flip x)=x := by ext <;> simp [flip]
lemma flip_mid {n:ℕ} (x:X n) : (1/2:ℝ) • (x+flip x)=axis n x.1 := by
  ext <;> simp [flip,axis] <;> ring
lemma g_pos {n:ℕ} (ρ:ℝ) (x u:X n) : 0<g ρ x u := exp_pos _
lemma g_le {n:ℕ} (ρ:ℝ) (x u:X n) : g ρ x u≤1 := by
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
lemma g_cont {n:ℕ} (ρ:ℝ) : Continuous (fun z:X n × X n=>g ρ z.1 z.2) := by
  unfold g
  exact Real.continuous_exp.comp ((sq_cont.comp (continuous_fst.sub continuous_snd)).neg.div_const _)
lemma G_pos (ρ t:ℝ) : 0<G ρ t := exp_pos _
lemma G_le (ρ t:ℝ) : G ρ t≤1 := by
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
lemma G_even (ρ t:ℝ) : G ρ (-t)=G ρ t := by simp [G]
lemma G_cont (ρ:ℝ) : Continuous (G ρ) := by unfold G; fun_prop
lemma G_anti {ρ a b:ℝ} (h:|a|≤|b|) : G ρ b≤G ρ a := by
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : |a|^2≤|b|^2 := by simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg a) h
  rw [sq_abs,sq_abs] at he
  linarith
lemma axis_factor {n:ℕ} (ρ s:ℝ) (u:X n) :
  g ρ (axis n s) u = G ρ (s-u.1)*G ρ u.2.1*G ρ u.2.2.1*(∏ i,G ρ (u.2.2.2 i)) := by
  unfold g sq G axis
  simp only [Prod.fst_sub,Prod.snd_sub,zero_sub,neg_sq,Pi.neg_apply]
  rw [neg_add,neg_add,neg_add,add_div,add_div,add_div,Real.exp_add,Real.exp_add,Real.exp_add]
  rw [← Real.exp_sum,← Finset.sum_neg_distrib, Finset.sum_div]

lemma f_bounds {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : 3/4≤f t ∧ f t≤1 := by unfold f; constructor <;> linarith [ht.1,ht.2]
lemma p_bounds {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : 0≤p t ∧ p t≤1 := by
  have h:=f_bounds ht
  exact ⟨mul_nonneg ht.1 (by linarith [h.1]), (mul_le_mul ht.2 h.2 (by linarith [h.1]) zero_le_one).trans_eq (one_mul _)⟩

end
end Sakata
