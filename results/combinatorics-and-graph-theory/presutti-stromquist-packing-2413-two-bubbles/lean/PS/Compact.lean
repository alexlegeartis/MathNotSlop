import PS.Edge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactify the parameter set, retaining both consistency equations.
We avoid assuming the original parameter set has a maximizer. -/
noncomputable section
namespace PS
open Set

abbrev Param := ℝ × ℝ × ℝ

/-- A jointly continuous extension off the contact locus. -/
def family (p : Param) (x : ℝ) :=
  max 0 (min x p.2.1 - p.1) + (branch p.2.2 (max x p.2.1) - branch p.2.2 p.2.1)

lemma family_eq {a b J : ℝ} (ab : a ≤ b) (e : branch J b = b-a) :
    family (a,b,J) = twoBubble a b J := by
  funext x
  simp only [family, twoBubble, piece]
  rcases le_total x b with l | l
  · rw [min_eq_left l, max_eq_right l, sub_self, add_zero, if_pos l]
    split <;> simp [max_def] <;> intro <;> linarith
  · rw [min_eq_right l, max_eq_left l, max_eq_right (sub_nonneg.mpr ab), e]
    split_ifs
    · have eq : x = b := by linarith
      rw [eq]; linarith
    · have eq : x = b := by linarith
      rw [eq]; linarith
    · ring

def locus : Set Param :=
  {p | p.1 ≤ p.2.1 ∧ branch p.2.2 p.2.1 = p.2.1 - p.1 ∧
    p.2.2 = (∫ t in (0:ℝ)..1, family p t)/2}

def domain := ((Icc (0:ℝ) 1) ×ˢ ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1))) ∩ locus

def objective (p : Param) := rate (family p) (bonus p.1 p.2.1 p.2.1)

lemma Candidate.mem {a b J} (s : Candidate a b J) : (a,b,J) ∈ domain := by
  refine ⟨⟨⟨s.ha,(s.ab.trans s.hb).le⟩,⟨s.bands.c0,s.hb.le⟩,s.j_nonneg,s.j_le⟩,
    s.ab.le,s.contact,?_⟩
  simp only [family_eq s.ab.le s.contact]
  exact s.consistent

lemma domain_compact : IsCompact domain := by
  have hi : Continuous (fun p : Param => ∫ t in (0:ℝ)..1, family p t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry family branch
    fun_prop
  have cl : IsClosed locus := by
    unfold locus
    simp only [setOf_and]
    refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter ?_ ?_)
    · unfold branch; apply isClosed_eq <;> fun_prop
    · exact isClosed_eq (by fun_prop) (hi.div_const _)
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right cl

lemma objective_cont : ContinuousOn objective domain := by
  have hi : Continuous (fun p : Param => ∫ t in (0:ℝ)..1, family p t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry family branch
    fun_prop
  have he : Continuous (fun p : Param => ∫ t in (0:ℝ)..1, energy (family p) t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p t => energy (family p) t)
    unfold Function.uncurry energy G family branch
    fun_prop
  unfold objective rate
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    unfold phi
    exact continuous_const.mul ((continuous_const.add (continuous_const.mul (hi.pow 2))).add he)
  · unfold bonus; fun_prop
  · rintro ⟨a,b,J⟩ ⟨⟨⟨ha,_⟩,⟨_,hb⟩,_⟩,ab,_,_⟩
    have h := (piece_bands ha ab le_rfl hb (branch J)).small
    dsimp only at *
    linarith

/-- A single three-band plot beats every member of §10. This includes
limits along sequences of different choices of the original parameters. -/
theorem uniform_gain :
    ∃ a b c u r, Bands u a b c ∧ Profile u ∧ c < 1 ∧
      (∀ x y J, Candidate x y J → proposed x y J ≤ r) ∧
      Rational.noteRate ≤ r ∧ r < rate u (bonus a b c) := by
  have small (h : ∀ x y J, Candidate x y J → proposed x y J ≤ Rational.noteRate) :
      ∃ a b c u r, Bands u a b c ∧ Profile u ∧ c < 1 ∧
        (∀ x y J, Candidate x y J → proposed x y J ≤ r) ∧
        Rational.noteRate ≤ r ∧ r < rate u (bonus a b c) := by
    obtain ⟨_,_,_,hc,hb,p,_,hl,_⟩ := Rational.witness_checked
    exact ⟨_,_,_,_,_,hb,p,hc,h,le_rfl,by rwa [Rational.witness_eval]⟩
  by_cases ne : domain.Nonempty
  swap
  · exact small (fun _ _ _ s => (ne ⟨_,s.mem⟩).elim)
  obtain ⟨⟨a,b,J⟩,hm,hmx⟩ := domain_compact.exists_isMaxOn ne objective_cont
  obtain ⟨⟨⟨ha,_⟩,⟨hb,hb'⟩,hj,_⟩,ab,e,cons⟩ := hm
  change a ≤ b at ab
  change branch J b = b-a at e
  have upper (x y K) (s : Candidate x y K) : proposed x y K ≤ proposed a b J := by
    have le : objective (x,y,K) ≤ objective (a,b,J) := hmx s.mem
    simpa only [objective,family_eq s.ab.le s.contact,family_eq ab e,proposed] using le
  rcases le_or_gt (proposed a b J) Rational.noteRate with l|l
  · exact small (fun x y K s => (upper x y K s).trans l)
  have hp : 0 < proposed a b J := lt_trans (by norm_num [Rational.noteRate]) l
  simp only [family_eq ab e] at cons
  rcases eq_or_lt_of_le hb' with rfl|lt
  · exact (l.not_ge (full_tail_bound ha ab e hj).le).elim
  rcases eq_or_lt_of_le ab with rfl|lt'
  · rcases eq_or_lt_of_le ha with rfl|h
    · exact (no_zero e cons).elim
    obtain ⟨k,c,hk,hc,hc',q,g⟩ := flat_gain h lt hj e hp
    exact ⟨_,_,_,_,_,piece_bands (h.trans hk).le hc.le le_rfl hc'.le _,q,hc',upper,l.le,g⟩
  · have s : Candidate a b J := ⟨ha,lt',lt,e,cons⟩
    obtain ⟨k,c,hk,hc,hc',q,g⟩ := s.improve hp
    exact ⟨_,_,_,_,_,piece_bands ha (lt'.trans hk).le hc.le hc'.le _,q,hc',upper,l.le,g⟩

end PS
