import ShapeFinal
import PsiBridge
import SharpCuts
open Set
namespace Matejicka
noncomputable section

lemma root_iff (P : Known) (x : ℝ) :
    Root x ↔ 0 < x ∧ J x=0 := by
  unfold Root J
  constructor
  · rintro ⟨hx,H⟩
    refine ⟨hx,?_⟩
    have hp := trigamma_pos P hx
    rw [div_eq_iff hp.ne'] at H
    linarith
  · rintro ⟨hx,H⟩
    refine ⟨hx,(div_eq_iff (trigamma_pos P hx).ne').mpr ?_⟩
    linarith

theorem unique_root (P : Known) : ∃! c : ℝ, Root c := by
  obtain ⟨c,hc0,hc,hn,hp⟩:=P.critical_sign
  refine ⟨c,(root_iff P _).mpr ⟨hc0,hc⟩,?_⟩
  intro x hx
  obtain ⟨hx0,he⟩:=(root_iff P _).mp hx
  rcases lt_trichotomy x c with h|h|h
  · linarith [hn x hx0 h]
  · exact h
  · linarith [hp x h]

/-- Full answer to the two parts of Matejíčka's 2018 Open Problem 2:
maximum admissible lower cutoff and minimum admissible upper cutoff are
the same, unique positive digamma threshold. -/
theorem matejicka2018 (P : Known) :
    ∃ c : ℝ, Root c ∧ (∀ x : ℝ, Root x ↔ x=c) ∧
      (∀ x : ℝ, LowerCutoff x ↔ 0 < x ∧ x≤c) ∧
      (∀ x : ℝ, UpperCutoff x ↔ c≤x) := by
  obtain ⟨c,hc0,hc,hn,hp⟩:=P.critical_sign
  have hr := (root_iff P c).mpr ⟨hc0,hc⟩
  have hl := lower_sign P hc0 hc hn
  have hu := upper_sign P hc0 hc hp
  refine ⟨c,hr,?_,fun x=>(exact_cuts hl hu x).1,fun x=>(exact_cuts hl hu x).2⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz,uniq⟩:=unique_root P
    exact (uniq x hx).trans (uniq c hr).symm
  · intro h
    exact h.symm ▸ hr

theorem same_threshold_is_best (P : Known) :
    ∃ c : ℝ, Root c ∧ IsGreatest {x|LowerCutoff x} c ∧
      IsLeast {x|UpperCutoff x} c := by
  obtain ⟨c,hr,_,hl,hu⟩:=matejicka2018 P
  refine ⟨c,hr,⟨(hl c).mpr ⟨hr.1,le_rfl⟩,?_⟩,⟨(hu c).mpr le_rfl,?_⟩⟩
  · intro x hx; exact ((hl x).mp hx).2
  · intro x hx; exact (hu x).mp hx

theorem unique_dilation_transition (P : Known) {r : ℝ} (hr : 1 < r) :
    ∃ z : ℝ, 0 < z ∧ D z (z*r)=0 ∧
      (∀ a : ℝ, 0 < a → a < z → D a (a*r) < 0) ∧
      (∀ a : ℝ, z < a → 0 < D a (a*r)) ∧
      (∀ a : ℝ, 0 < a → D a (a*r)=0 → a=z) := by
  obtain ⟨c,hc0,hc,hn,hp⟩:=P.critical_sign
  exact one_crossing P (lower_sign P hc0 hc hn) (upper_sign P hc0 hc hp) hr

#print axioms psi_eq_gamma_ratio
#print axioms matejicka2018
#print axioms same_threshold_is_best
#print axioms unique_root
#print axioms unique_dilation_transition
#print axioms lower_sign
#print axioms upper_sign
end
end Matejicka
