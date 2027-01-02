import Known
import RootData
noncomputable section
namespace DG
/-- The first two large positive-zero terms and positive zero ordering of Senouf (1996),
    Theorem 1.1 and Eqs. (1.5)–(1.7), for exp(-x^(2m)).
    The constants absorb the positive p^(1/(p-1)) normalization. -/
def SenoufInput : Prop := ∀ m : ℕ, 2≤m → Nonempty (RootData (PolyF m) (r (2*(m:ℝ))))

theorem r_ratio {p q : ℝ} (hq : 2<q) (hpq : q<p) : 1<r q/r p ∧ r q/r p<2 := by
  have hp := hq.trans hpq
  have hrp := (r_bounds hp).1
  have hrq := (r_bounds hq).2
  have hr : r p<r q := by
    unfold r
    apply (div_lt_div_iff₀ (by linarith : 0<p-1) (by linarith : 0<q-1)).mpr
    nlinarith only [hpq]
  have hpos : 0<r p := by linarith
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩

theorem root_data_actual (S : SenoufInput) {p : ℝ} (hp : 2<p) (he : EvenOrder p) :
    Nonempty (RootData (F p 1) (r p)) := by
  obtain ⟨m,e⟩ := he
  have hm : 2≤m := by
    have H : (1:ℝ)<(m:ℝ) := by linarith [hp,e]
    exact Nat.succ_le_of_lt (by exact_mod_cast H)
  subst p
  have eF : F (2*(m:ℝ)) 1 = PolyF m := funext (even_F m)
  rw [eF]
  exact S m hm

theorem even_obstruction (S : SenoufInput) {p q b : ℝ} (hq : 2<q) (hpq : q≤p) (hb : 0<b)
    (strict : p=q → 1<b) (hep : EvenOrder p) (heq : EvenOrder q)
    (hz : ∀ z : ℂ, F p 1 z=0 → F q 1 ((b:ℂ)*z)=0) : False := by
  have hp : 2<p := hq.trans_le hpq
  obtain ⟨P⟩ := root_data_actual S hp hep
  have hrp : 0<r p := lt_trans zero_lt_one (r_bounds hp).1
  by_cases e : p=q
  · subst q
    exact exclude_equal P hrp (strict rfl) hz
  · obtain ⟨Q⟩ := root_data_actual S hq heq
    have hh := r_ratio hq (lt_of_le_of_ne hpq (Ne.symm e))
    exact exclude_unequal P Q hrp hb hh.1 hh.2 hz

end DG
