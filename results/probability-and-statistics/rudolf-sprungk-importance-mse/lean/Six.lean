import Bernoulli
namespace RS
set_option maxHeartbeats 1500000 in
lemma run_six (q : ℝ) (n : ℕ) (x : ℝ) :
    run q (fun t => t^6) n x =
      let v := q*(1-q)
      let s := 1-2*q
      let z := (n:ℝ)*v
      x^6 + 15*x^4*z + 20*x^3*z*s +
      15*x^2*(z*(1-6*v)+3*z^2) +
      6*x*(z*s*(1-12*v)+10*z^2*s) +
      z*(1-30*v+120*v^2) + z^2*(25-130*v) + 15*z^3 := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [run, ih, ih, Nat.cast_succ]; ring
end RS
