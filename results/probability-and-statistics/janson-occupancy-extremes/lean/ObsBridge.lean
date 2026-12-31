import Observe
open scoped ENNReal
namespace Janson
theorem obs_bridge {β : Type*} (p q : DLaw ℕ) (h b n : ℕ) (d : ℝ≥0∞)
    (H : RelativeClose p q b d) (f : (Fin n → ℕ) → β) :
    TVClose (push (iid p n) (fun x => f (fun i => obs h (x i))))
      (push (iid q n) (fun x => f (fun i => obs h (x i))))
      (d * (n * p.prob (upperSet h)) + n * p.prob (tailSet b) + n * q.prob (tailSet b)) := by
  have htv := tv_push (tv_iid_bound _ _ _ (observe_tv p q h b d H) n) f
  rw [← iid_push, ← iid_push, push_comp, push_comp, mul_add, mul_add,
      mul_left_comm (n : ℝ≥0∞) d] at htv
  exact htv
end Janson
