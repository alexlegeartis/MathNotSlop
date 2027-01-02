import GaugeForm
open Matrix
open scoped Matrix
namespace KNS
lemma coin_edges (C : Coin) :
    (‖C.C 0 0‖ = 1 → V C = Z) ∧ (‖C.C 0 0‖ = 0 → V C = -Z) := by
  obtain ⟨a,b,c⟩ := gauge_norms C
  constructor
  · intro h
    have h01 : C.C 0 1 = 0 := norm_eq_zero.mp (by nlinarith)
    have h10 : C.C 1 0 = 0 := norm_eq_zero.mp (by rw [c,h01,norm_zero])
    have e : Z*C.C=C.C*Z := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z,Matrix.mul_apply,Fin.sum_univ_two,h01,h10]
    rw [V,Matrix.mul_assoc,e,← Matrix.mul_assoc,C.left,one_mul]
  · intro h
    have h00 : C.C 0 0=0 := norm_eq_zero.mp h
    have h11 : C.C 1 1=0 := norm_eq_zero.mp (b.trans h)
    have e : Z*C.C=C.C*(-Z) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z,Matrix.mul_apply,Fin.sum_univ_two,h00,h11]
    rw [V,Matrix.mul_assoc,e,← Matrix.mul_assoc,C.left,one_mul]
lemma edge_rec (C : Coin) (n : ℕ) :
    (‖C.C 0 0‖ = 1 → A C (n+1)=1+A C n) ∧
    (‖C.C 0 0‖ = 0 → A C (n+1)= -(1+A C n)) := by
  have hh := recurrence C n
  constructor
  · intro h
    simpa only [B,(coin_edges C).1 h,A] using hh
  · intro h
    have he : emb (-Z) = -(emb Z) := map_neg (singAdd 0) Z
    have ee : emb (-Z)*K C (n+1)= -(emb Z*K C (n+1)) := by
      rw [he]
      exact neg_mul (emb Z) (K C (n+1))
    rw [B,(coin_edges C).2 h,ee,map_neg,Complex.neg_re,neg_div] at hh
    change -A C (n+1)=1+A C n at hh
    linarith
theorem edge_proj (C : Coin) (n : ℕ) :
    (‖C.C 0 0‖=1 → B C n=A C n) ∧ (‖C.C 0 0‖=0 → B C n= -A C n) := by
  constructor
  · intro h
    simp only [B,(coin_edges C).1 h,A]
  · intro h
    have he : emb (-Z) = -(emb Z) := map_neg (singAdd 0) Z
    have ee : emb (-Z)*K C n= -(emb Z*K C n) := by
      rw [he]
      exact neg_mul (emb Z) (K C n)
    rw [B,(coin_edges C).2 h,ee,map_neg,Complex.neg_re,neg_div,A]
theorem edge_diagonal (C : Coin) (h : ‖C.C 0 0‖=1) (n : ℕ) : A C n=n ∧ B C n=n := by
  have ha (m : ℕ) : A C m=m := by
    induction m with
    | zero => simp [A,K_zero]
    | succ m ih => rw [(edge_rec C m).1 h,ih,Nat.cast_succ]; ring
  refine ⟨ha n,?_⟩
  rw [(edge_proj C n).1 h,ha]

theorem edge_anti_B (C : Coin) (h : ‖C.C 0 0‖=0) (n : ℕ) : B C (n+1)=1-B C n := by
  have hb := (edge_proj C n).2 h
  rw [recurrence]
  linarith

theorem edge_anti (C : Coin) (h : ‖C.C 0 0‖=0) (n : ℕ) : B C n=(if n%2=0 then (0:ℝ) else 1) ∧ A C n= -B C n := by
  have hb (m : ℕ) : B C m=if m%2=0 then (0:ℝ) else 1 := by
    induction m with
    | zero => simp [B,K_zero]
    | succ m ih =>
      rw [edge_anti_B C h,ih]
      by_cases hm : m%2=0
      · have hh : (m+1)%2≠0 := by omega
        simp [hm,hh]
      · have hh : (m+1)%2=0 := by omega
        simp [hm,hh]
  refine ⟨hb n,?_⟩
  linarith [(edge_proj C n).2 h]
end KNS
