import Base
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ST
open Set Filter
open scoped BigOperators
noncomputable section

/-- A slightly finer mesh than the paper avoids the individual monotonicity
checks entirely: on each cell use the right polynomial endpoint and left
exponential endpoint. Degree 16 suffices. All finite tests are *exact*. -/
def D : ℕ := 400
def Mdeg : ℕ := 16
def Scale : ℕ := 1000000000
def eden (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Mdeg+1), k^j*D^(Mdeg-j)*(Mdeg.factorial/j.factorial)
def enum : ℕ := Scale*D^Mdeg*Mdeg.factorial
def E (k : ℕ) : ℕ := enum/eden k+1

theorem eden_pos (k : ℕ) : 0<eden k := by
  have hh : (0:ℕ)∈Finset.range (Mdeg+1) := by norm_num [Mdeg]
  have h := Finset.single_le_sum (f:=fun j=>k^j*D^(Mdeg-j)*(Mdeg.factorial/j.factorial))
    (fun j _=> Nat.zero_le _) hh
  have h0 : 0<k^0*D^(Mdeg-0)*(Mdeg.factorial/(0:ℕ).factorial) := by norm_num [D,Mdeg,Nat.factorial]
  exact h0.trans_le h

theorem generic_ceil (a b : ℕ) (hb : 0<b) : a ≤ (a/b+1)*b := by
  have h := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  nlinarith
theorem enum_le (k : ℕ) : enum ≤ E k*eden k :=
  generic_ceil enum (eden k) (eden_pos k)

theorem eden_cast (k : ℕ) :
    (eden k:ℝ) = ((D:ℝ)^Mdeg*(Mdeg.factorial:ℝ))*
      (∑ j ∈ Finset.range (Mdeg+1), ((k:ℝ)/(D:ℝ))^j/(j.factorial:ℝ)) := by
  unfold eden
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤Mdeg := by have h := Finset.mem_range.mp hj; omega
  have hfact : (j.factorial:ℝ)≠0 := by positivity
  have hD : (D:ℝ)≠0 := by norm_num [D]
  push_cast
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') hfact,div_pow]
  rw [show (D:ℝ)^Mdeg=(D:ℝ)^(Mdeg-j)*(D:ℝ)^j by rw [← pow_add,Nat.sub_add_cancel hj']]
  field_simp [hD,hfact]

theorem exp_trunc_le (x : ℝ) (hx : 0≤x) :
    (∑ j ∈ Finset.range (Mdeg+1), x^j/(j.factorial:ℝ))≤Real.exp x := by
  have hh := NormedSpace.expSeries_div_hasSum_exp x
  rw [Real.exp_eq_exp_ℝ]
  rw [← hh.tsum_eq]
  exact hh.summable.sum_le_tsum _ (fun j _=>by positivity)

theorem E_upper (k : ℕ) : (Scale:ℝ)*Real.exp (-((k:ℝ)/D)) ≤ (E k:ℝ) := by
  have hD : 0<(D:ℝ) := by norm_num [D]
  have hfac : 0<(Mdeg.factorial:ℝ) := by positivity
  have hp := Real.exp_pos ((k:ℝ)/D)
  have hm := mul_pos (pow_pos hD Mdeg) hfac
  have he := mul_le_mul_of_nonneg_left (exp_trunc_le ((k:ℝ)/D) (div_nonneg (Nat.cast_nonneg k) hD.le)) hm.le
  rw [← eden_cast k] at he
  have hE : 0≤(E k:ℝ) := Nat.cast_nonneg _
  have hn : (enum:ℝ) ≤ (E k:ℝ)*(eden k:ℝ) := by exact_mod_cast enum_le k
  have hb := hn.trans (mul_le_mul_of_nonneg_left he hE)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ hp]
  refine le_of_mul_le_mul_left ?_ hm
  have hb' : (Scale:ℝ)*(D:ℝ)^Mdeg*(Mdeg.factorial:ℝ)≤
      (E k:ℝ)*(((D:ℝ)^Mdeg*(Mdeg.factorial:ℝ))*Real.exp ((k:ℝ)/D)) := by
    simpa [enum,Nat.cast_mul,Nat.cast_pow] using hb
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hb'

def compactTerm (i n : ℕ) : ℕ := n^3*(n^2*(i+1)-2*D)*E ((n^2-1)*i)
def compactSum (i : ℕ) : ℕ := compactTerm i 2 + compactTerm i 3 + compactTerm i 4 + compactTerm i 5
def compactGood (i : ℕ) : Prop := compactSum i+D*Scale/1000 < (2*D-i-1)*Scale

instance (i : ℕ) : Decidable (compactGood i) := inferInstanceAs (Decidable (_ < _))

-- Pure kernel computation with finite Nat inputs. No native_decide or external oracle.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem compact_check : ∀ i : Fin 280, compactGood (200+i.val) := by decide

theorem compact_certificate (i : ℕ) (hl : 200 ≤ i) (hu : i < 480) : compactGood i := by
  have hh : i-200<280 := by omega
  have hc := compact_check ⟨i-200,hh⟩
  simpa [Nat.add_sub_of_le hl] using hc

def largeTerm (n : ℕ) : ℕ := 36*n*(n^2-1)^2*E ((n^2-1)*480)
def largeSum : ℕ := largeTerm 2+largeTerm 3+largeTerm 4+largeTerm 5

theorem large_certificate : 100*largeSum<73*25*Scale := by decide

end
end ST
