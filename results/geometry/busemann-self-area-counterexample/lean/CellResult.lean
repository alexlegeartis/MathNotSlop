import Explicit

namespace BusemannCertificate

def value (p : QPoly) (x : ℝ) : ℝ := eval x (castList p)

theorem value_loc (p : QPoly) (i : Nat) (u : ℝ) :
    value (loc i p) u = value p ((i : ℝ)/128 + u/128) := by
  simp only [value,loc,cast_subst,eval_subst]
  push_cast
  ring_nf

theorem concreteCell (i : Nat) (hi : i < 128) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    let x := (i : ℝ)/128 + u/128
    0 < value R x ∧ 0 < value T x ∧ 0 < value M x ∧ 0 < value Den x ∧
    value Num x / value Den x ≤ value (qrow i) u := by
  have v := List.all_eq_true.mp exact_replay i (List.mem_range.mpr hi)
  have vs := of_decide_eq_true v
  obtain ⟨hr,ht,hm,hd,hq⟩ := vs
  have p := cellPos (loc i R) u h0 h1 hr
  have t := cellPos (loc i T) u h0 h1 ht
  have m := cellPos (loc i M) u h0 h1 hm
  have d := cellPos (loc i Den) u h0 h1 hd
  have q := cellUpper (loc i Den) (loc i Num) (qrow i) u h0 h1 hd hq
  change 0 < value (loc i R) u at p
  change 0 < value (loc i T) u at t
  change 0 < value (loc i M) u at m
  change 0 < value (loc i Den) u at d
  change value (loc i Num) u / value (loc i Den) u ≤ value (qrow i) u at q
  rw [value_loc] at p t m d
  rw [value_loc,value_loc] at q
  exact ⟨p,t,m,d,q⟩

end BusemannCertificate
#print axioms BusemannCertificate.concreteCell
