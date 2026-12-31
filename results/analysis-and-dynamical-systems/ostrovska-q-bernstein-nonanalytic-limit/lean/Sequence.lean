import Glue
import Mathlib.Topology.UniformSpace.UniformApproximation
open Filter Set Finset Polynomial
open scoped Topology BigOperators Polynomial
noncomputable section
namespace QB

def rate (j : ℕ) : ℝ := (1/2:ℝ)^j
theorem rate_pos (j : ℕ) : 0<rate j := by unfold rate; positivity
theorem rate_succ (j : ℕ) : rate (j+1)=rate j/2 := by unfold rate; rw [pow_succ]; ring
theorem rate_anti : Antitone rate := by
  unfold rate; exact (pow_right_strictAnti₀ (by norm_num : 0<(1/2:ℝ)) (by norm_num)).antitone
theorem rate_limit : Tendsto rate atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

structure State (q : ℝ) (M : ℕ) (t : ℕ→ℝ) where
  f : ℝ→ℝ
  good : Good q M t f
  N : ℕ

def StepSpec {q : ℝ} {M : ℕ} {t : ℕ→ℝ} (j : ℕ) (s : State q M t) (r : State q M t × ℝ[X]) : Prop :=
    s.N < r.1.N ∧ (∀ x, |r.1.f x-s.f x| ≤ rate j/2) ∧
      (∀ x∈I, |r.2.eval x-s.f x| < rate j/4) ∧
      (∀ n<r.1.N, ∀ k≤n, r.1.f (node q n k)=s.f (node q n k)) ∧
      (∀ n≥r.1.N, ∀ k≤n, r.1.f (node q n k)=coord q n k r.2) ∧ r.2.natDegree≤r.1.N

theorem exists_step (T : TietzeBound) {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t)
    (j : ℕ) (s : State q M t) : ∃ r, StepSpec j s r := by
  obtain ⟨g,N,P,hg,hN,h1,h2,h3,h4,h5⟩ := stage T hq hB ht s.good s.N (show 0<rate j/4 by positivity [rate_pos j])
  refine ⟨(⟨g,hg,N⟩,P),hN,?_,h2,h3,h4,h5⟩
  intro x; have H := h1 x; dsimp; linarith

def next (T : TietzeBound) {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t)
    (j : ℕ) (s : State q M t) : State q M t × ℝ[X] := Classical.choose (exists_step T hq hB ht j s)

def seq (T : TietzeBound) {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t)
    (s0 : State q M t) : ℕ→State q M t
  | 0 => s0
  | j+1 => (next T hq hB ht j (seq T hq hB ht s0 j)).1

-- Geometric errors telescope, uniformly in x.
theorem telescoping {f : ℕ→ℝ→ℝ} (h : ∀ j x, |f (j+1) x-f j x| ≤ rate j/2) :
    ∀ k j : ℕ, j≤k → ∀ x, |f k x-f j x| ≤ rate j-rate k := by
  intro k
  induction k with
  | zero =>
    intro j hj x
    have he : j=0 := by omega
    subst j
    simp
  | succ k ih =>
    intro j hj x
    by_cases H : j=k+1
    · subst j; simp
    · have hJ : j≤k := by omega
      have H1 := ih j hJ x
      have H2 := h k x
      have H3 : |f (k+1) x-f j x| ≤ |f (k+1) x-f k x|+|f k x-f j x| := abs_sub_le ..
      rw [rate_succ]; linarith

theorem uniform_limit {f : ℕ→ℝ→ℝ} (h : ∀ j x, |f (j+1) x-f j x| ≤ rate j/2) (hc : ∀ j, Continuous (f j)) :
    ∃ g : ℝ→ℝ, Continuous g ∧ (∀ x, Tendsto (fun j=>f j x) atTop (𝓝 (g x))) ∧
      ∀ j x, |f j x-g x| ≤ rate j := by
  have HT := telescoping h
  have Hc : ∀ x, CauchySeq (fun j=>f j x) := by
    intro x; rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (rate_limit.eventually_lt_const hε)
    refine ⟨N,fun n hn=>?_⟩
    rw [Real.dist_eq]
    have hT := HT n N hn x
    linarith [rate_pos n,hN N le_rfl]
  have Hlim : ∀ x, ∃ y, Tendsto (fun j=>f j x) atTop (𝓝 y) := fun x=>cauchySeq_tendsto_of_complete (Hc x)
  choose g hg using Hlim
  have Hbound : ∀ j x, |f j x-g x| ≤ rate j := by
    intro j x
    have Hlim := ((tendsto_const_nhds (x:=f j x)).sub (hg x)).abs
    apply le_of_tendsto Hlim
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [abs_sub_comm]
    have HH := HT k j hk x
    linarith [rate_pos k]
  have Huni : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [rate_limit.eventually_lt_const hε] with j hj
    intro x
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (Hbound j x) hj
  exact ⟨g,Huni.continuous (Eventually.of_forall hc).frequently,hg,Hbound⟩

-- Every level of the final witness comes from one polynomial stage.
theorem block_choice {N : ℕ→ℕ} (hN : StrictMono N) (h0 : N 0=0) {n J : ℕ} (hn : N (J+1)≤n) :
    ∃ j≥J, N (j+1)≤n ∧ n<N (j+2) := by
  have hlarge : ∀ m, m≤N m := by
    intro m; induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have H := hN (show m<m+1 by omega); omega
  have hEx : ∃ m, n<N m := ⟨n+1,by have := hlarge (n+1); omega⟩
  let r := Nat.find hEx
  have hr : n<N r := Nat.find_spec hEx
  have hjr : J+1<r := by
    by_contra! h
    have H := hN.monotone h
    omega
  let j := r-2
  refine ⟨j,by omega,?_,?_⟩
  · have H : ¬n<N (j+1) := Nat.find_min hEx (show j+1<r by omega)
    omega
  · have he : j+2=r := by omega
    rwa [he]

theorem persistence {q : ℝ} {F : ℕ→ℝ→ℝ} {N : ℕ→ℕ} (hN : StrictMono N)
    (h : ∀ j n, n<N (j+1) → ∀ k≤n, F (j+1) (node q n k)=F j (node q n k))
    {j n k : ℕ} (hn : n<N (j+1)) (hk : k≤n) : ∀ m≥j, F m (node q n k)=F j (node q n k) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have H : j=0 := by omega
    subst j
    rfl
  | succ m ih =>
    intro hm
    by_cases he : j=m+1
    · subst j; rfl
    · have hj : j≤m := by omega
      have hN' := hN.monotone (show j+1≤m+1 by omega)
      rw [h m n (lt_of_lt_of_le hn hN') k hk,ih hj]

theorem witness (T : TietzeBound) (U : PartitionUnity) {q : ℝ} (hq : 1<q) :
    ∃ (f : ℝ→ℝ) (t : ℕ→ℝ), Continuous f ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ j, t j∈Ioo (0:ℝ) 1) ∧ f 0=0 ∧ (∀ j, f (t j)=Real.sqrt (t j)) ∧
      TendstoUniformlyOn (fun n=>bern q n f) f atTop I := by
  obtain ⟨M,hB⟩ := bound_exists hq
  obtain ⟨t,ht⟩ := trace_exists hq
  obtain ⟨f0,hf0⟩ := initial_good T hq M ht
  let s0 : State q M t := ⟨f0,hf0,0⟩
  let s := seq T hq hB ht s0
  let F : ℕ→ℝ→ℝ := fun j=>(s j).f
  let N : ℕ→ℕ := fun j=>(s j).N
  let P : ℕ→ℝ[X] := fun j=>(next T hq hB ht j (s j)).2
  have hs : ∀ j, StepSpec j (s j) (s (j+1),P j) := by
    intro j
    have H := Classical.choose_spec (exists_step T hq hB ht j (s j))
    exact H
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun j=>(hs j).1
  have hN0 : N 0=0 := rfl
  have h1 : ∀ j x, |F (j+1) x-F j x| ≤ rate j/2 := fun j=>(hs j).2.1
  have h2 : ∀ j x, x∈I → |(P j).eval x-F j x| < rate j/4 := fun j=>(hs j).2.2.1
  have h3 : ∀ j n, n<N (j+1) → ∀ k≤n, F (j+1) (node q n k)=F j (node q n k) := fun j=>(hs j).2.2.2.1
  have h4 : ∀ j n, N (j+1)≤n → ∀ k≤n, F (j+1) (node q n k)=coord q n k (P j) := fun j=>(hs j).2.2.2.2.1
  have h5 : ∀ j, (P j).natDegree≤N (j+1) := fun j=>(hs j).2.2.2.2.2
  obtain ⟨f,hf,hlim,herr⟩ := uniform_limit h1 (fun j=>(s j).good.1)
  have hf0 : f 0=0 := by
    apply tendsto_nhds_unique (hlim 0)
    have he : (fun j=>F j 0)=fun _=>(0:ℝ) := funext (fun j=>(s j).good.2.1)
    rw [he]; exact tendsto_const_nhds
  have hft : ∀ j, f (t j)=Real.sqrt (t j) := by
    intro j
    apply tendsto_nhds_unique (hlim (t j))
    have h : (fun k=>F k (t j))=fun _=>Real.sqrt (t j) := funext (fun k=>(s k).good.2.2.2.2 j)
    rw [h]; exact tendsto_const_nhds
  refine ⟨f,t,hf,ht.1,ht.2.1,fun j=>(ht.2.2 j).1,hf0,hft,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (rate_limit.eventually_lt_const (show 0<ε/2 by linarith))
  filter_upwards [eventually_ge_atTop (N (J+1))] with n hn
  obtain ⟨j,hj,hNj,hNj'⟩ := block_choice hN hN0 hn
  have Hval : ∀ k≤n, f (node q n k)=coord q n k (P j) := by
    intro k hk
    have hp := persistence hN h3 (j:=j+1) hNj' hk
    have H : (fun m : ℕ=>F m (node q n k)) =ᶠ[atTop] (fun _=>coord q n k (P j)) := by
      filter_upwards [eventually_ge_atTop (j+1)] with m hm
      rw [hp m hm,h4 j n hNj k hk]
    exact tendsto_nhds_unique (hlim _) (tendsto_const_nhds.congr' H.symm)
  intro x hx
  have Heval : bern q n f x=(P j).eval x := by
    unfold bern
    calc
      (∑ k∈range (n+1), f (node q n k)*basis q n k x) = ∑ k∈range (n+1),coord q n k (P j)*basis q n k x := by
        apply sum_congr rfl; intro k hk; rw [Hval k (by have := mem_range.mp hk; omega)]
      _ = _ := coord_identity U hq (P j) (le_trans (h5 j) hNj) x hx
  rw [Heval,dist_comm,Real.dist_eq]
  have H1 := h2 j x hx
  have H2 := herr j x
  have H3 := hJ j hj
  exact lt_of_le_of_lt (abs_sub_le ..) (by linarith)

end QB
