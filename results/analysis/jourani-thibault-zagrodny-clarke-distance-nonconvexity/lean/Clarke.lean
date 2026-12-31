import Distance

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Slope (f : H→ℝ) (y : H) (t : ℝ) (v : H) : ℝ :=
  (f (y+t • v)-f y)/t

/-- An upper bound for the Clarke upper directional derivative, expressed
without any extended-real conventions: the standard neighborhood limsup
inequality, allowing every epsilon > 0. -/
def UpperSlope (f : H→ℝ) (x v : H) (a : ℝ) : Prop :=
  ∀ ε>0, ∃ δ>0, ∀ (y : H) (t : ℝ), dist y x<δ → 0<t → t<δ →
    Slope f y t v≤a+ε

def SeqUpper (f : H→ℝ) (x v : H) (a : ℝ) : Prop :=
  ∀ (ys : ℕ→H) (ts : ℕ→ℝ),
    Tendsto ys atTop (𝓝 x) → Tendsto ts atTop (𝓝 0) → (∀ n,0<ts n) →
    ∀ ε>0, ∀ᶠ n in atTop, Slope f (ys n) (ts n) v≤a+ε

/-- Equivalence of the two-base-variable neighborhood limsup bound and
the moving-base sequence definition (metric first countability). -/
theorem upper_iff_seq {f : H→ℝ} {x v : H} {a : ℝ} :
    UpperSlope f x v a ↔ SeqUpper f x v a := by
  constructor
  · intro h ys ts hy ht hpos ε he
    obtain ⟨δ,hδ,hh⟩ := h ε he
    have hY := (Metric.tendsto_nhds.1 hy) δ hδ
    have hT := (tendsto_order.1 ht).2 δ hδ
    filter_upwards [hY,hT] with n hnY hnT
    exact hh (ys n) (ts n) hnY (hpos n) hnT
  · intro h
    unfold UpperSlope
    by_contra! hbad
    obtain ⟨ε,hε,hbad⟩ := hbad
    let r : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
    have hr : ∀ n,0<r n := fun n=>by dsimp [r]; positivity
    choose ys ts hy hpos ht hviol using (fun n=>hbad (r n) (hr n))
    have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hyLim : Tendsto ys atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrLim (fun _=>dist_nonneg) (fun n=>(hy n).le))
    have htLim : Tendsto ts atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrLim (fun n=>(hpos n).le) (fun n=>(ht n).le)
    obtain ⟨n,hn⟩ := (h ys ts hyLim htLim hpos ε hε).exists
    exact (not_lt_of_ge hn) (hviol n)

/-- Real Hilbert form of the Clarke subdifferential: support inequality
against every directional upper bound. For locally Lipschitz f, this is
exactly <ξ,v> ≤ limsup_{y→x,t↓0}(f(y+tv)-f(y))/t under Riesz. -/
def ClarkeSubdiff (f : H→ℝ) (x : H) : Set H :=
  {ξ | ∀ (v : H) (a : ℝ), UpperSlope f x v a → ⟪ξ,v⟫≤a}

def LocallyLipschitz (f : H→ℝ) (x : H) : Prop :=
  ∃ r L : ℝ, 0<r ∧ 0≤L ∧ ∀ y z : H, dist y x<r → dist z x<r →
    |f y-f z|≤L*dist y z

/-- Clarke's classical support representation (Optimization and Nonsmooth
Analysis, Prop. 2.1.2(b)) in real Hilbert/Riesz form: the upper derivative
is the support function of the generalized gradient for locally Lipschitz
functions. The reverse implication here is already definitional. -/
def ClarkeSupport (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ (f : H→ℝ) (x : H), LocallyLipschitz f x → ∀ (v : H) (a : ℝ),
    (∀ ξ∈ClarkeSubdiff f x, ⟪ξ,v⟫≤a) → UpperSlope f x v a

def StrictSlope (f : H→ℝ) (x v : H) (a : ℝ) : Prop :=
  ∀ (ys : ℕ→H) (ts : ℕ→ℝ),
    Tendsto ys atTop (𝓝 x) → Tendsto ts atTop (𝓝 0) → (∀ n,0<ts n) →
    Tendsto (fun n=>Slope f (ys n) (ts n) v) atTop (𝓝 a)

theorem strict_upper {f : H→ℝ} {x v : H} {a : ℝ} (h : StrictSlope f x v a) :
    UpperSlope f x v a := by
  apply upper_iff_seq.mpr
  intro ys ts hy ht hp ε hε
  exact ((tendsto_order.1 (h ys ts hy ht hp)).2 (a+ε) (by linarith)).mono
    (fun n hn=>hn.le)

theorem strict_le_upper {f : H→ℝ} {x v : H} {a b : ℝ}
    (h : StrictSlope f x v a) (hb : UpperSlope f x v b) : a≤b := by
  let ys : ℕ→H := fun _=>x
  let ts : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have hy : Tendsto ys atTop (𝓝 x) := tendsto_const_nhds
  have ht : Tendsto ts atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n,0<ts n := fun _=>by dsimp [ts]; positivity
  have hlim := h ys ts hy ht hp
  by_contra! hn
  let ε := (a-b)/3
  have he : 0<ε := by dsimp [ε]; linarith
  have hlow := (tendsto_order.1 hlim).1 (a-ε) (by linarith)
  have hu := upper_iff_seq.mp hb ys ts hy ht hp ε he
  obtain ⟨n,hn1,hn2⟩ := (hlow.and hu).exists
  dsimp [ε] at *
  linarith

theorem clarke_singleton_of_strict {f : H→ℝ} {x g : H}
    (h : ∀ v,StrictSlope f x v ⟪g,v⟫) :
    ClarkeSubdiff f x={g} := by
  ext ξ
  rw [mem_singleton_iff]
  constructor
  · intro hξ
    have hh : ∀ v, ⟪ξ,v⟫≤⟪g,v⟫ := fun v=>hξ v _ (strict_upper (h v))
    have H := hh (ξ-g)
    rw [←sub_nonpos] at H
    rw [←inner_sub_left,real_inner_self_eq_norm_sq] at H
    have he : ‖ξ-g‖=0 := by nlinarith [norm_nonneg (ξ-g)]
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · rintro rfl
    intro v a ha
    exact strict_le_upper (h v) ha

theorem distSq_locallyLipschitz (S : Set H) (x : H) :
    LocallyLipschitz (distSq S) x := by
  let b := Metric.infDist x S+1
  have hb : 0≤b := by dsimp [b]; linarith [infDist_nonneg (x:=x) (s:=S)]
  refine ⟨1,2*b,zero_lt_one,by positivity,?_⟩
  intro y z hy hz
  have hyb : Metric.infDist y S≤b := by
    have H := infDist_le_infDist_add_dist (x:=y) (y:=x) (s:=S)
    dsimp [b]
    linarith
  have hzb : Metric.infDist z S≤b := by
    have H := infDist_le_infDist_add_dist (x:=z) (y:=x) (s:=S)
    dsimp [b]
    linarith
  have hy0 := infDist_nonneg (x:=y) (s:=S)
  have hz0 := infDist_nonneg (x:=z) (s:=S)
  have hd : |Metric.infDist y S-Metric.infDist z S|≤dist y z := by
    apply abs_le.mpr
    constructor
    · have H := infDist_le_infDist_add_dist (x:=z) (y:=y) (s:=S)
      rw [dist_comm z y] at H
      linarith
    · have H := infDist_le_infDist_add_dist (x:=y) (y:=z) (s:=S)
      linarith
  unfold distSq
  rw [show (Metric.infDist y S)^2-(Metric.infDist z S)^2=
    (Metric.infDist y S-Metric.infDist z S)*(Metric.infDist y S+Metric.infDist z S) by ring,
    abs_mul,abs_of_nonneg (add_nonneg hy0 hz0)]
  have H := mul_le_mul hd (show Metric.infDist y S+Metric.infDist z S≤2*b by linarith)
    (add_nonneg hy0 hz0) dist_nonneg
  simpa [mul_comm] using H

namespace Data
variable (d : Data H)

/-- Strict Gâteaux differentiability of F* for every direction, using
two-sided moving-base quotient bounds and weak optimizer continuity. -/
theorem val_strict (wc : WeakCompactness H) (hne : d.NoTopEigen) (p v : H) :
    StrictSlope d.val p v ⟪v,d.optim wc p⟫ := by
  intro ys ts hy ht hp
  let ws : ℕ→H := fun n=>ys n+ts n • v
  have hw : Tendsto ws atTop (𝓝 p) := by
    have htv : Tendsto (fun n=>ts n • v) atTop (𝓝 ((0:ℝ) • v)) :=
      ht.smul tendsto_const_nhds
    simpa [ws] using hy.add htv
  have hl := d.optim_weak_tends wc hne hy v
  have hu := d.optim_weak_tends wc hne hw v
  have hb (n : ℕ) := d.val_diff_bounds wc (ys n) (ws n)
  have hineq : ∀ n,⟪v,d.optim wc (ys n)⟫≤Slope d.val (ys n) (ts n) v ∧
      Slope d.val (ys n) (ts n) v≤⟪v,d.optim wc (ws n)⟫ := by
    intro n
    have H := hb n
    rw [show ws n-ys n=ts n • v by dsimp [ws]; abel,real_inner_smul_left,real_inner_smul_left] at H
    unfold Slope
    change ⟪v,d.optim wc (ys n)⟫≤(d.val (ws n)-d.val (ys n))/ts n ∧
      (d.val (ws n)-d.val (ys n))/ts n≤⟪v,d.optim wc (ws n)⟫
    exact ⟨(le_div_iff₀ (hp n)).2 (by simpa [mul_comm] using H.1),
      (div_le_iff₀ (hp n)).2 (by simpa [mul_comm] using H.2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n=>(hineq n).1) (fun n=>(hineq n).2)

/-- The normalized q−F* identity yields the exact strict derivative of
the squared distance, generalized directly to arbitrary positive M. -/
theorem distance_strict (wc : WeakCompactness H) (hne : d.NoTopEigen) (x v : H) :
    StrictSlope (distSq d.S) x v ⟪(2:ℝ) • x-(2:ℝ) • d.optim wc ((2:ℝ) • x),v⟫ := by
  intro ys ts hy ht hp
  let ps : ℕ→H := fun n=>(2:ℝ) • ys n
  let rs : ℕ→ℝ := fun n=>2*ts n
  have hpLim : Tendsto ps atTop (𝓝 ((2:ℝ) • x)) := tendsto_const_nhds.smul hy
  have hrLim : Tendsto rs atTop (𝓝 0) := by simpa [rs] using ht.const_mul 2
  have hrpos : ∀ n,0<rs n := fun n=>mul_pos (by norm_num) (hp n)
  have hVal := d.val_strict wc hne ((2:ℝ) • x) v ps rs hpLim hrLim hrpos
  have hInner : Tendsto (fun n=>⟪ys n,v⟫) atTop (𝓝 ⟪x,v⟫) :=
    hy.inner tendsto_const_nhds
  have hQ : Tendsto (fun n=>Slope q (ys n) (ts n) v) atTop (𝓝 (2*⟪x,v⟫)) := by
    have hh := (hInner.const_mul 2).add (ht.mul_const (q v))
    refine (show Tendsto (fun n=>2*⟪ys n,v⟫+ts n*q v) atTop (𝓝 (2*⟪x,v⟫)) by simpa using hh).congr ?_
    intro n
    unfold Slope q
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs]
    have hn := (hp n).ne'
    rw [abs_of_pos (hp n)]
    field_simp [hn]
    <;> ring
  have hT := hQ.sub (hVal.const_mul 2)
  have hgl : (2*⟪x,v⟫-2*⟪v,d.optim wc ((2:ℝ) • x)⟫)=
      ⟪(2:ℝ) • x-(2:ℝ) • d.optim wc ((2:ℝ) • x),v⟫ := by
    simp only [inner_sub_left,real_inner_smul_left]
    rw [real_inner_comm (d.optim wc ((2:ℝ) • x)) v]
  rw [hgl] at hT
  refine hT.congr ?_
  intro n
  have he : (2:ℝ) • (ys n+ts n • v)=ps n+rs n • v := by
    simp [ps,rs,smul_add,smul_smul]
  unfold Slope
  rw [d.distance_conjugate wc hne,d.distance_conjugate wc hne,he]
  change ((q (ys n+ts n • v)-q (ys n))/ts n)-
     2*((d.val (ps n+rs n • v)-d.val (ps n))/rs n)=
     (q (ys n+ts n • v)-d.val (ps n+rs n • v)-(q (ys n)-d.val (ps n)))/ts n
  dsimp [rs]
  field_simp [(hp n).ne']
  <;> ring

theorem clarke_singleton (wc : WeakCompactness H) (hne : d.NoTopEigen) (x : H) :
    ClarkeSubdiff (distSq d.S) x=
      { (2:ℝ) • x-(2:ℝ) • d.optim wc ((2:ℝ) • x) } :=
  clarke_singleton_of_strict (d.distance_strict wc hne x)

end Data

#print axioms upper_iff_seq
#print axioms clarke_singleton_of_strict
#print axioms distSq_locallyLipschitz
#print axioms Data.val_strict
#print axioms Data.distance_strict
#print axioms Data.clarke_singleton
end JTZ
