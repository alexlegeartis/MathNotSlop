import Affine
import Except
namespace EPPF
open scoped ENNReal
open MeasureTheory Filter
noncomputable section

theorem general_factor_normalize (P : Law) (hp : PairsPos P) (hs : Single P)
    (U : ℕ → ℕ→ℝ) (hu : ∀ n k, 0≤U n k)
    (gf : ∀ l, P.p l=U (total l) l.length*(l.map (weights P)).prod) :
    NormalizedGibbs P := by
  obtain ⟨q,hq⟩ := hs
  have pair (a b : ℕ) :
      P.p [a,b] = U (a+b+2) 2 * (weights P a * weights P b) := by
    simpa [total,Nat.add_assoc] using gf [a,b]
  have posV (a b : ℕ) : 0<U (a+b+2) 2 := by
    have H := hp a b
    rw [pair] at H
    exact pos_of_mul_pos_left H (mul_nonneg (weights_pos P hp a).le (weights_pos P hp b).le)
  have fpair (a b : ℕ) :
      U (a+b+3) 2 * (f P a + f P b) = (1-q (a+b+2) 2)*U (a+b+2) 2 := by
    have H := P.cons [a,b]
    rw [hq] at H
    simp only [joins,ext,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
    rw [show total [a,b]=a+b+2 by simp [total]] at H
    simp only [List.length_cons,List.length_nil] at H
    rw [pair a b,pair (a+1) b,pair a (b+1),
      show a+1+b+2=a+b+3 by omega,show a+(b+1)+2=a+b+3 by omega] at H
    simp only [weights] at H
    have W := mul_pos (weights_pos P hp a) (weights_pos P hp b)
    apply mul_right_cancel₀ W.ne'
    norm_num at H
    linear_combination -H
  have ff : ∀ a, f P (a+1)+f P 0=f P a+f P 1 := by
    intro a
    have H := fpair (a+1) 0
    have J := fpair a 1
    rw [show a+1+0+3=a+1+3 by omega,show a+1+0+2=a+1+2 by omega] at H
    have hV := posV (a+1) 1
    rw [show a+1+1+2=a+1+3 by omega] at hV
    exact mul_left_cancel₀ hV.ne' (H.trans J.symm)
  obtain ⟨c,hc,h⟩ := affine_positive (f P) (f_zero P hp) (f_pos P hp) ff
  by_cases hz : c=0
  · subst c
    refine ⟨U,hu,Or.inl ?_⟩
    intro l
    rw [gf l]
    have H : ∀ a, weights P a = 1 := fun a => (weights_affine P 0 h a).trans (weights_flat a)
    rw [funext H,List.prod_map_one,mul_one]
  · have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    refine ⟨fun n k => U n k*c^(n-k),fun n k => mul_nonneg (hu n k) (by positivity),
      Or.inr ⟨1-1/c,by have := one_div_pos.mpr hc'; linarith,?_⟩⟩
    intro l
    rw [gf l,funext (weights_affine P c h),prod_rising c hc']
    dsimp only
    rw [show total l-l.length=l.sum by simp [total]]
    ring

theorem gibbs_scale_factor (P : Law) (hp : PairsPos P) (g : Gibbs P) :
    ∃ U : ℕ→ℕ→ℝ, (∀ n k, 0≤U n k) ∧
      ∀ l, P.p l=U (total l) l.length*(l.map (weights P)).prod := by
  obtain ⟨W,V,hw,hW,hV,gf⟩ := g
  have pair (a b : ℕ) : P.p [a,b] = V (a+b+2) 2 * (W a*W b) := by
    simpa [total,Nat.add_assoc] using gf [a,b]
  have fac (a : ℕ) : f P a = W (a+1)/(W a * W 1) := by
    unfold f ratio
    rw [pair (a+1) 0,pair a 1,hw,mul_one]
    rw [show a+1+0+2=a+1+2 by omega]
    have H := hp a 1
    rw [pair] at H
    have hVpos := pos_of_mul_pos_left H (mul_nonneg (hW a).le (hW 1).le)
    field_simp [hVpos.ne',(hW a).ne',(hW 1).ne']
  have scale (a : ℕ) : W a = W 1^a * weights P a := by
    induction a with
    | zero => simp [weights,hw]
    | succ a ih =>
      rw [weights,pow_succ,fac a]
      have E : W a ≠ 0 := (hW a).ne'
      field_simp [(hW 1).ne',E]
      rw [ih]
      ring
  have prod (l : List ℕ) : (l.map W).prod = W 1^l.sum*(l.map (weights P)).prod := by
    induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [scale a,ih,pow_add]
      ring
  refine ⟨fun n k=>V n k*W 1^(n-k),fun n k=>mul_nonneg (hV n k) (pow_nonneg (hW 1).le _),?_⟩
  intro l
  rw [gf l,prod l]
  dsimp only
  rw [show total l-l.length=l.sum by simp [total]]
  ring

theorem flat_gibbs_exception (R : PaintLaw) (P : Law) (h : Represents R P)
    (ho : OneAtom R) (g : Gibbs P) : NormalizedGibbs P := by
  have p22 : P.p [1,1]=0 := by
    apply (p_zero_iff R P h _).mpr
    filter_upwards [ho] with x hx
    intro H
    rcases H with H|⟨d,H⟩
    · exact hx H
    · exact hx (by simpa [ns_cons,ns_nil] using H)
  have p31 : P.p [2,0]=0 := by
    obtain ⟨W,V,hw,hW,hV,hp⟩ := g
    rw [hp [1,1]] at p22
    have F : V 4 2=0 := by
      have E : V 4 2 * (W 1*W 1)=0 := by simpa [total] using p22
      exact (mul_eq_zero.mp E).resolve_right (mul_pos (hW 1) (hW 1)).ne'
    rw [hp [2,0]]
    simp [total,F]
  have no_co : ∀ᵐ x ∂R.μ, x.2=0 ∨ ¬capacity x.1 1 := by
    filter_upwards [(p_zero_iff R P h _).mp p31] with x hx
    by_cases H : x.2=0
    · exact Or.inl H
    · right
      intro c
      exact hx (Or.inr ⟨pos_iff_ne_zero.mpr H,by simpa [ns_cons,ns_nil] using c⟩)
  refine ⟨fun n k=>P.p (shape n k),fun n k=>P.nonneg _,Or.inl ?_⟩
  intro l
  by_cases H : nonsing l≤1
  · apply P.symm
    change l.Perm (shape (total l) l.length)
    rw [shape,← normal_eq]
    exact ns_normal l H
  · have Hpos : 2≤nonsing l := by omega
    have hlen : 2≤l.length := by
      have B : nonsing l≤l.length := by
        unfold nonsing
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin l.length)) (fun j => 0 < l[j])
      omega
    have hsum : 0<l.sum := by
      by_contra! hsum
      have E : total l=l.length := by unfold total; omega
      have Z := (ns_total l).mpr E
      omega
    have zero_shape (m : List ℕ) (hm : 2≤m.length) (hn : 0<nonsing m) : P.p m=0 := by
      apply (p_zero_iff R P h _).mpr
      filter_upwards [ho,no_co] with x hx hc
      intro E
      rcases E with E|⟨hd,E⟩
      · exact hx fun i hi=>E i (by omega)
      · rcases hc with z|c
        · exact (ne_of_gt hd) z
        · exact c fun i hi=>E i (by omega)
    rw [zero_shape l hlen (by omega)]
    symm
    apply zero_shape
    · simp [shape,show l.length≠0 by omega]
      omega
    · simp [shape,total,show l.length≠0 by omega,ns_cons,ns_rep,hsum]

theorem normalized_gibbs_general (R : PaintLaw) (P : Law) (h : Represents R P)
    (g : Gibbs P) : NormalizedGibbs P := by
  by_cases H : Possible R 2
  · have hp : PairsPos P := fun a b => p_pos_of_possible R P h [a,b] (by simpa using H)
    obtain ⟨U,hU,F⟩ := gibbs_scale_factor P hp g
    exact general_factor_normalize P hp (single_gibbs g) U hU F
  · exact flat_gibbs_exception R P h (one_of_not_possible_two R H) g
end
end EPPF
