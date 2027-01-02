import Feet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace Langi
open Filter Set Topology
namespace Data
variable (D : Data)
def Birkhoff (x d : V) : Prop := ∀ t : ℝ, D.F x ≤ D.F (x+t•d)
lemma birkhoff_iff (x d : V) : D.Birkhoff x d ↔ dot (D.g x) d=0 := by
  by_cases hx : x=0
  · subst x
    simp [Birkhoff,g,D.zero,D.nonneg]
  constructor
  · intro h
    have H : IsLocalMin (fun t : ℝ => D.F (x+t•d)) 0 := by
      refine Eventually.of_forall fun t => ?_
      simpa only [zero_smul,add_zero] using h t
    exact H.hasDerivAt_eq_zero (D.line_derivative hx d)
  · intro h t
    have H := D.le x (x+t•d)
    rwa [dot_add,D.self,dot_smul,h,mul_zero,add_zero] at H
lemma projection_min {x d : V} (hd : d≠0) (t : ℝ) :
    D.F (x-D.par x d•d)≤D.F (x-t•d) := by
  have H := (D.birkhoff_iff _ _).mpr (D.par_res hd x) (D.par x d-t)
  have he : x-D.par x d•d+(D.par x d-t)•d=x-t•d := by rw [sub_smul]; abel
  rwa [he] at H
lemma projection_unique {x d : V} (hd : d≠0) (t : ℝ)
    (h : ∀ s : ℝ, D.F (x-t•d)≤D.F (x-s•d)) : t=D.par x d := by
  symm
  apply D.par_proj hd
  apply (D.birkhoff_iff _ _).mp
  intro r
  have he : x-t•d+r•d=x-(t-r)•d := by rw [sub_smul]; abel
  rw [he]; exact h _
def Critical (b c : V) : Prop :=
  HasDerivAt (fun t : ℝ => D.F (D.hb b c-D.ha b c+t•(c-b)) + D.F (D.hc b c-D.ha b c+t•(c-b))) 0 0 ∧
  HasDerivAt (fun t : ℝ => D.F (D.ha b c-D.hb b c+t•c) + D.F (D.hc b c-D.hb b c+t•c)) 0 0 ∧
  HasDerivAt (fun t : ℝ => D.F (D.ha b c-D.hc b c+t•b) + D.F (D.hb b c-D.hc b c+t•b)) 0 0
def PedalProperty : Prop := ∀ b c, D.Good b c → D.Critical b c
lemma critical_iff_billiard : D.PedalProperty ↔ D.Billiard := by
  constructor
  · intro h b c hn
    obtain ⟨nab,nac,nbc⟩ := D.distinct_feet hn
    obtain ⟨ha,hb,hc⟩ := h b c hn
    exact ⟨(D.critical_bounce (sub_ne_zero.mpr nab.symm) (sub_ne_zero.mpr nac.symm) _).mp ha,
      (D.critical_bounce (sub_ne_zero.mpr nab) (sub_ne_zero.mpr nbc.symm) _).mp hb,
      (D.critical_bounce (sub_ne_zero.mpr nac) (sub_ne_zero.mpr nbc) _).mp hc⟩
  · intro h b c hn
    obtain ⟨nab,nac,nbc⟩ := D.distinct_feet hn
    obtain ⟨ha,hb,hc⟩ := h b c hn
    exact ⟨(D.critical_bounce (sub_ne_zero.mpr nab.symm) (sub_ne_zero.mpr nac.symm) _).mpr ha,
      (D.critical_bounce (sub_ne_zero.mpr nab) (sub_ne_zero.mpr nbc.symm) _).mpr hb,
      (D.critical_bounce (sub_ne_zero.mpr nac) (sub_ne_zero.mpr nbc) _).mpr hc⟩
end Data
end Langi
