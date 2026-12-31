import PolyCoords
import CollisionBound
open Filter Set Finset Polynomial
open scoped Topology BigOperators Polynomial
noncomputable section
namespace QB

def I : Set ℝ := Icc 0 1

def weight (q : ℝ) (M : ℕ) : ℝ[X] := X^(M+1) * ∏ l∈range (M+1), (X-C (invPow q l))

theorem weight_low (q : ℝ) (M : ℕ) (R : ℝ[X]) (i : ℕ) (hi : i≤M) :
    ((weight q M)*R).coeff i=0 := by
  unfold weight
  have h : ¬ (M + 1 ≤ i) := by omega
  rw [mul_assoc,coeff_X_pow_mul',if_neg h]

theorem weight_zero_of {q : ℝ} {M : ℕ} {x : ℝ} (h : x=0 ∨ ∃ l≤M,x=invPow q l) :
    (weight q M).eval x=0 := by
  unfold weight
  simp only [eval_mul,eval_pow,eval_X,eval_prod,eval_sub,eval_C]
  rcases h with rfl|⟨l,hl,rfl⟩
  · simp
  · have H : ∏ i∈range (M+1), (invPow q l-invPow q i)=0 :=
      prod_eq_zero (mem_range.mpr (by omega : l<M+1)) (sub_self _)
    rw [H,mul_zero]

theorem weight_zero_iff {q : ℝ} {M : ℕ} {x : ℝ} : (weight q M).eval x=0 ↔
    x=0 ∨ ∃ l≤M,x=invPow q l := by
  constructor
  · unfold weight
    simp only [eval_mul,eval_pow,eval_X,eval_prod,eval_sub,eval_C]
    intro H
    rcases mul_eq_zero.mp H with H|H
    · exact Or.inl (eq_zero_of_pow_eq_zero H)
    · obtain ⟨l,hl,heq⟩ := prod_eq_zero_iff.mp H
      exact Or.inr ⟨l,by have := mem_range.mp hl; omega,sub_eq_zero.mp heq⟩
  · exact weight_zero_of

theorem weight_poly_approx (W : ℝ[X]) {f : ℝ→ℝ} (hf : Continuous f)
    (hz : ∀ x∈I, W.eval x=0 → f x=0) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℝ[X], ∀ x∈I, |(W*R).eval x-f x| < ε := by
  let E := I ∩ {x : ℝ | ε/4≤|f x|}
  have hI : IsCompact I := isCompact_Icc
  have hE : IsCompact E := hI.inter_right (isClosed_le continuous_const hf.abs)
  obtain ⟨b,hb,hbmax⟩ := hI.exists_isMaxOn (show I.Nonempty from ⟨0,by simp [I]⟩) hf.abs.continuousOn
  let B := |f b|+1
  have hB : 0<B := by dsimp [B]; positivity
  have hbB : ∀ x∈I, |f x| < B := by intro x hx; have H : |f x| ≤ |f b| := hbmax hx; dsimp [B]; linarith
  -- A positive lower bound for W² wherever f is not small.
  have hδ : ∃ δ:ℝ, 0<δ ∧ ∀ x∈E, δ≤(W.eval x)^2 := by
    by_cases h : E.Nonempty
    · obtain ⟨a,ha,hamin⟩ := hE.exists_isMinOn h (W.continuous.pow 2).continuousOn
      refine ⟨(W.eval a)^2,?_ ,fun x hx=>hamin hx⟩
      have hn : W.eval a≠0 := by
        intro hzero
        have H := hz a ha.1 hzero
        have H' := ha.2
        change ε/4≤|f a| at H'
        rw [H,abs_zero] at H'; linarith
      positivity
    · exact ⟨1,by norm_num,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  obtain ⟨δ,hδ,hδE⟩ := hδ
  let a := ε*δ/(4*B)
  have ha : 0<a := div_pos (mul_pos hε hδ) (by positivity)
  let g : ℝ→ℝ := fun x => f x*W.eval x/((W.eval x)^2+a)
  have hg : Continuous g := (hf.mul W.continuous).div (W.continuous.pow 2 |>.add continuous_const) (fun x => by positivity)
  have H : ∀ x∈I, |W.eval x*g x-f x| ≤ ε/4 := by
    intro x hx
    have Hpos : 0<(W.eval x)^2+a := by positivity
    have heq : W.eval x*g x-f x=-(f x*a/((W.eval x)^2+a)) := by dsimp [g]; field_simp [Hpos.ne']; ring
    rw [heq,abs_neg,abs_div,abs_mul,abs_of_pos ha,abs_of_pos Hpos]
    apply (div_le_iff₀ Hpos).2
    by_cases hsmall : |f x| < ε/4
    · nlinarith [mul_nonneg (show 0≤ε/4 by positivity) (sq_nonneg (W.eval x)),mul_nonneg (sub_nonneg.mpr hsmall.le) ha.le]
    · have hde := hδE x ⟨hx,not_lt.mp hsmall⟩
      have hhB := hbB x hx
      have he : B*a=ε*δ/4 := by dsimp [a]; field_simp [hB.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hhB.le) ha.le,mul_nonneg (show 0≤ε/4 by positivity) (sub_nonneg.mpr hde),mul_nonneg (show 0≤ε/4 by positivity) ha.le]
  obtain ⟨z,hz',hzmax⟩ := hI.exists_isMaxOn (show I.Nonempty from ⟨0,by simp [I]⟩) W.continuous.abs.continuousOn
  let C0 := |W.eval z|+1
  have hC : 0<C0 := by dsimp [C0]; positivity
  obtain ⟨R,hR⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn (ε/(4*C0)) (div_pos hε (by positivity))
  refine ⟨R,fun x hx => ?_⟩
  rw [eval_mul]
  have HE : W.eval x*R.eval x-f x=W.eval x*(R.eval x-g x)+(W.eval x*g x-f x) := by ring
  rw [HE]
  apply lt_of_le_of_lt (abs_add_le ..)
  rw [abs_mul]
  have H1 := (lt_div_iff₀ (show 0<4*C0 by positivity)).1 (hR x hx)
  have H2 : |W.eval x| ≤ C0 := by have H : |W.eval x| ≤ |W.eval z| := hzmax hx; dsimp [C0]; linarith
  have H3 := H x hx
  nlinarith [mul_nonneg (sub_nonneg.mpr H2) (abs_nonneg (R.eval x-g x))]

end QB
