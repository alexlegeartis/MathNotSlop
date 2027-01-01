import StarFamilies
namespace Trace
variable {n d s a b : ℕ}
lemma MX_formula (hd : 0 < d) (hn : d ≤ n) :
    MX n d s a b = N n d * (((n-d:ℕ):ℝ)/n * s.choose a + (d:ℝ)/n * s.choose b) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
  have ht := ratio_card_pred_star hd hn
  unfold MX G alpha A0 B0 N
  simp only [layer_card, Nat.cast_sub hn]
  field_simp
  <;> linarith only [congrArg (fun x : ℝ => x*((s.choose b:ℝ)-s.choose a)) ht]
lemma MY_formula (ha : 0 < a) (hb : 0 < b) (hasA : a ≤ s) (hbs : b ≤ s) :
    MY n d s a b = N n d * ((a:ℝ)/s * s.choose a + (b:ℝ)/s * s.choose b) := by
  have hp : (0:ℝ) < s := by exact_mod_cast ha.trans_le hasA
  have ht := ratio_card_pred ha hasA
  have hu := ratio_card_pred_star hb hbs
  rw [Nat.cast_sub hasA] at ht
  unfold MY H A0 D J
  rw [layer_card, ← mul_add]
  congr 1
  field_simp
  <;> linarith only [ht,hu]
end Trace
