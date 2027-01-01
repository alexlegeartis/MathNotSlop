import Expr
import Jet
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
def qjet (j : ℕ) (p : Expr) : ℕ → ℂ[X] := Classical.choose (expr_jets j p).2
lemma qjet_eval (j : ℕ) (p : Expr) (x : ℂ) (n : ℕ) :
    tc (exprF j p x) n=(qjet j p n).eval x :=
  Classical.choose_spec (expr_jets j p).2 x n
lemma qjet_exists {j : ℕ} {p : Expr} {x : ℂ}
    (hnz : ¬ exprF j p x =ᶠ[𝓝 (0:ℂ)] (fun _ => 0)) :
    ∃ n, qjet j p n ≠ 0 := by
  by_contra! h
  have ha := (expr_jets j p).1 x
  have hall (n : ℕ) : iteratedDeriv n (exprF j p x) 0=0 := by
    have hh := qjet_eval j p x n
    rw [h n,eval_zero] at hh
    unfold tc at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (by exact_mod_cast n.factorial_ne_zero)
  have he : analyticOrderAt (exprF j p x) 0=⊤ := by
    apply ENat.eq_top_iff_forall_ge.2
    intro n
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2 (fun i _ => hall i)
  apply hnz
  exact analyticOrderAt_eq_top.1 he
lemma den_factor (j : ℕ) (q : Expr) (h : ℕ) (hlow : ∀ i<h, qjet j q i=0)
    (x : ℂ) : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
       exprF j q x =ᶠ[𝓝 (0:ℂ)] (fun w => w^h*u w) := by
  have ha := (expr_jets j q).1 x
  have hh : (h:ℕ∞)≤analyticOrderAt (exprF j q x) 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2
    intro i hi
    have he := qjet_eval j q x i
    rw [hlow i hi,eval_zero] at he
    unfold tc at he
    exact (div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast i.factorial_ne_zero)
  obtain ⟨u,hu,he⟩ := (natCast_le_analyticOrderAt ha).1 hh
  refine ⟨u,hu,?_⟩
  filter_upwards [he] with z hz
  simpa [smul_eq_mul] using hz
lemma factor_coeff {j : ℕ} {q : Expr} {h : ℕ} {x : ℂ} {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (he : exprF j q x =ᶠ[𝓝 (0:ℂ)] (fun w => w^h*u w)) (n : ℕ) :
    tc u n=(qjet j q (h+n)).eval x := by
  rw [← qjet_eval]
  rw [tc_congr he,tc_pow_mul hu,if_pos (Nat.le_add_right h n),Nat.add_sub_cancel_left]
structure QuotientData (j : ℕ) (p q : Expr) where
  h : ℕ
  d : ℂ[X]
  d_ne : d≠0
  N : ℂ → ℂ → ℂ
  analytic : ∀ x, d.eval x≠0 → AnalyticAt ℂ (N x) 0
  representation : ∀ n, d.eval (x (n+j)) ≠ 0 →
    ∀ᶠ w in 𝓝[≠] (0:ℂ), rational j p q (x (n+j)+w)=N (x (n+j)) w/w^h
  coefficient : ∀ n, ∃ A : ℂ[X], ∀ x, d.eval x≠0 →
    tc (N x) n=A.eval x/(d.eval x)^(n+1)
def quotient_data {j : ℕ} (p q : Expr)
    (hq : ¬ exprF j q (x j) =ᶠ[𝓝 (0:ℂ)] (fun _ => 0)) :
    QuotientData j p q := by
  classical
  have ex := qjet_exists hq
  let h := Nat.find ex
  have hh : qjet j q h≠0 := Nat.find_spec ex
  have hlow : ∀ i<h, qjet j q i=0 := fun i hi => not_not.mp (Nat.find_min ex hi)
  choose u hu he using den_factor j q h hlow
  let d := qjet j q h
  let N := fun x w => exprF j p x w/u x w
  have hc (x : ℂ) (n : ℕ) : tc (u x) n=(qjet j q (h+n)).eval x :=
    factor_coeff (hu x) (he x) n
  have h0 (x : ℂ) : u x 0=d.eval x := by simpa [tc_zero,d] using hc x 0
  have hana (x : ℂ) (hx : d.eval x≠0) : AnalyticAt ℂ (N x) 0 :=
    ((expr_jets j p).1 x).div (hu x) (by rwa [h0])
  refine ⟨h,d,hh,N,hana,?_,?_⟩
  · intro n hn
    have hne : ∀ᶠ w in 𝓝 (0:ℂ), u (x (n+j)) w≠0 :=
      (hu _).continuousAt.eventually_ne (by rwa [h0])
    filter_upwards [(he (x (n+j))).filter_mono nhdsWithin_le_nhds,
      hne.filter_mono nhdsWithin_le_nhds] with w hw hwu
    unfold rational N
    rw [expr_phase,expr_phase,hw]
    ring
  · intro k
    have hrec (n : ℕ) (x : ℂ) (hx : x ∈ (Set.univ : Set ℂ)) (hd : d.eval x≠0) :
       tc (N x) n * (qjet j q (h+0)).eval x +
         (∑ i ∈ Finset.range n,tc (N x) i*(qjet j q (h+(n-i))).eval x)
             = (qjet j p n).eval x := by
      have hh' : (fun w => N x w*u x w) =ᶠ[𝓝 (0:ℂ)] exprF j p x := by
        filter_upwards [(hu x).continuousAt.eventually_ne (by rwa [h0] : u x 0≠0)] with w hw
        unfold N
        field_simp [hw]
      have htc := tc_congr hh' n
      rw [tc_mul (hana x hd) (hu x),qjet_eval] at htc
      simp only [hc,Finset.sum_range_succ,Nat.sub_self] at htc
      rw [← htc]
      ring
    obtain ⟨A,hA⟩ := quotient_jet (qjet j p) (fun n => qjet j q (h+n))
      (fun n x => tc (N x) n) Set.univ hrec k
    refine ⟨A,fun x hx => ?_⟩
    exact (eq_div_iff (pow_ne_zero _ hx)).2 (by simpa [d] using hA x (Set.mem_univ _) hx)
end
end Synge
