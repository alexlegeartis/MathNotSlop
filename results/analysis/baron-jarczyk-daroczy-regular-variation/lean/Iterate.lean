import Kernel
open Filter Set Topology Function
namespace Dar
noncomputable section
def iter (g : ℝ→ℝ) (n : ℕ) := (K^[n]) g
lemma iter_zero (g : ℝ→ℝ) : iter g 0=g := rfl
lemma iter_succ (g : ℝ→ℝ) (n : ℕ) : iter g (n+1)=K (iter g n) := Function.iterate_succ_apply' K n g
lemma iter_add (g : ℝ→ℝ) (m n : ℕ) : iter g (m+n)=iter (iter g n) m := Function.iterate_add_apply K m n g
lemma iter_bound {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (k : ℕ) : Bounded (iter g k) B := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [iter_succ]; exact K_bound ih
lemma iter_cont {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hc : ContinuousOn g (Ioi 0)) (k : ℕ) :
    ContinuousOn (iter g k) (Ioi 0) := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [iter_succ]; exact K_cont (iter_bound hg k) ih
lemma iter_lower {g : ℝ→ℝ} {B m : ℝ} (hg : Bounded g B) (hm : ∀ x>0,m≤g x) (k : ℕ) :
    ∀ x>0,m≤ iter g k x := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [iter_succ]; exact fun x hx=>K_lower (iter_bound hg k) ih hx
lemma iter_contract {g h : ℝ→ℝ} {B C D : ℝ} (hg : Bounded g B) (hh : Bounded h C)
    (hd : ∀ x>0,|g x-h x|≤D) (k : ℕ) : ∀ x>0,|iter g k x-iter h k x|≤D := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [iter_succ,iter_succ]
    exact fun x hx=>K_diff (iter_bound hg k) (iter_bound hh k) hx (fun n=>ih _ (jump_pos hx n))
/-- Deterministic threshold propagation: every jump from y≥δ adds at least δ². -/
lemma iter_pull {g h : ℝ→ℝ} {B C D δ : ℝ} (hg : Bounded g B) (hh : Bounded h C) (hδ : 0<δ)
    (N j : ℕ) (H : ∀ y≥δ+((j+N:ℕ):ℝ)*δ^2, |g y-h y|≤D) :
    ∀ x≥δ+(j:ℝ)*δ^2, |iter g N x-iter h N x|≤D := by
  induction N generalizing j with
  | zero =>
    simpa [iter_zero] using H
  | succ N ih =>
    intro x hx
    have hxδ : δ≤x := (le_add_of_nonneg_right (by positivity : 0≤(j:ℝ)*δ^2)).trans hx
    have hx0 : 0<x := hδ.trans_le hxδ
    rw [iter_succ,iter_succ]
    refine K_diff (iter_bound hg N) (iter_bound hh N) hx0 fun n=>?_
    apply ih (j+1) (fun y hy=>H y (by simpa only [Nat.cast_add,Nat.cast_succ,add_assoc,add_comm,add_left_comm] using hy))
    have hj := jump_min hx0 n
    have hs : δ^2≤x^2 := sq_le_sq' (by linarith) hxδ
    push_cast
    nlinarith
lemma iter_step {g : ℝ→ℝ} {B A : ℝ} (hg : Bounded g B) (hA : 0≤A)
    (hd : ∀ x≥2,|K g x-g x|≤A/Real.log x) (k : ℕ) :
    ∀ x≥2,|iter g (k+1) x-iter g k x|≤A*(1/2:ℝ)^k/Real.log x := by
  induction k with
  | zero => intro x hx; simpa [iter_succ,iter_zero] using hd x hx
  | succ k ih =>
    intro x hx
    have hx0 : 0<x := by linarith
    have hlx : 0<Real.log x := Real.log_pos (by linarith)
    rw [congrFun (iter_succ g (k+1)) x,congrFun (iter_succ g k) x]
    refine K_diff (iter_bound hg (k+1)) (iter_bound hg k) hx0 fun n=>?_
    have hj : 2≤ jump x n := by nlinarith [jump_min hx0 n]
    have H := jump_log (by linarith : 1<x) n
    refine (ih _ hj).trans ?_
    calc
      _ ≤ A*(1/2:ℝ)^k/(2*Real.log x) :=
        div_le_div_of_nonneg_left (mul_nonneg hA (by positivity)) (by positivity) H
      _ = _ := by rw [pow_succ]; ring
lemma iter_tel {g : ℝ→ℝ} {B A : ℝ} (hg : Bounded g B) (hA : 0≤A)
    (hd : ∀ x≥2,|K g x-g x|≤A/Real.log x) {x : ℝ} (hx : 2≤x) (n m : ℕ) :
    |iter g (n+m) x-iter g n x|≤2*A/Real.log x*((1/2:ℝ)^n-(1/2:ℝ)^(n+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ]
    have h := iter_step hg hA hd (n+m) x hx
    calc
      _ = |(iter g (n+m+1) x-iter g (n+m) x)+(iter g (n+m) x-iter g n x)| := by congr 1; ring
      _ ≤ |iter g (n+m+1) x-iter g (n+m) x|+|iter g (n+m) x-iter g n x| := abs_add_le _ _
      _ ≤ A*(1/2:ℝ)^(n+m)/Real.log x+2*A/Real.log x*((1/2:ℝ)^n-(1/2:ℝ)^(n+m)) := add_le_add h ih
      _ = _ := by rw [pow_succ]; ring
lemma iter_tail_large {g : ℝ→ℝ} {B A : ℝ} (hg : Bounded g B) (hA : 0≤A)
    (hd : ∀ x≥2,|K g x-g x|≤A/Real.log x) {x : ℝ} (hx : 2≤x) {n m : ℕ} (hnm : n≤m) :
    |iter g m x-iter g n x|≤2*A/Real.log x*(1/2:ℝ)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact (iter_tel hg hA hd hx n k).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (div_nonneg (by positivity) (Real.log_pos (by linarith)).le))
def UCauchy (g : ℝ→ℝ) (δ : ℝ) : Prop :=
  ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ m≥N, ∀ x≥δ, |iter g m x-iter g n x|≤ε
lemma iter_cauchy_defect {g : ℝ→ℝ} {B A δ : ℝ} (hg : Bounded g B) (hA : 0≤A) (hδ : 0<δ)
    (hd : ∀ x≥2,|K g x-g x|≤A/Real.log x) : UCauchy g δ := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((2-δ)/δ^2)
  have he : 2≤δ+(N:ℝ)*δ^2 := by
    have H := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN
    linarith
  let C := 2*A/Real.log 2
  have hc : 0≤C := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul C)
  have ht' : Tendsto (fun n : ℕ=>C*(1/2:ℝ)^n) atTop (𝓝 0) := by simpa using ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht'.eventually (gt_mem_nhds hε))
  refine ⟨N+M,fun n hn m hm x hx=>?_⟩
  let i := n-N
  let j := m-N
  have hi : N+i=n := by dsimp [i]; omega
  have hj : N+j=m := by dsimp [j]; omega
  have hiM : M≤ i := by dsimp [i]; omega
  have hjM : M≤ j := by dsimp [j]; omega
  rw [←hi,←hj,iter_add,iter_add]
  apply iter_pull (iter_bound hg j) (iter_bound hg i) hδ N 0 ?_ x (by simpa using hx)
  intro y hy
  have hy2 : 2≤y := he.trans (by simpa using hy)
  have hly : 0<Real.log y := Real.log_pos (by linarith)
  have HL : 2*A/Real.log y≤C := div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hy2)
  rcases le_total i j with hij|hji
  · exact (iter_tail_large hg hA hd hy2 hij).trans ((mul_le_mul_of_nonneg_right HL (by positivity)).trans (hM i hiM).le)
  · rw [abs_sub_comm]
    exact (iter_tail_large hg hA hd hy2 hji).trans ((mul_le_mul_of_nonneg_right HL (by positivity)).trans (hM j hjM).le)
end
end Dar
