import Dual
import Oracle
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Metric Classical
open scoped BigOperators
namespace CMP

def monotoneExtend {n:ℕ} (x:QV n) (z:V n) (t:ℝ) : ℝ :=
  let S:Finset (Fin n) := Finset.univ.filter (fun j=>(x j:ℝ)  ≤  t)
  if h:S.Nonempty then z (S.max' h) else if hn:0<n then z ⟨0,hn⟩ else 0

lemma monotone_extend {n:ℕ} {x:QV n} (hx:StrictMono x) {z:V n} (hz:Monotone z) :
    Interpolable 1 x z := by
  refine ⟨monotoneExtend x z,?_,?_⟩
  · rw [KMonotone,if_pos rfl]
    intro a b hab
    unfold monotoneExtend
    dsimp
    by_cases ha:(Finset.univ.filter (fun j:Fin n=>(x j:ℝ) ≤ a)).Nonempty
    · have hb:(Finset.univ.filter (fun j:Fin n=>(x j:ℝ) ≤ b)).Nonempty:=by
        obtain ⟨i,hi⟩:=ha
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hab⟩⟩
      rw [dif_pos ha,dif_pos hb]
      apply hz
      apply Finset.le_max'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.max'_mem _ ha)).2.trans hab⟩
    · rw [dif_neg ha]
      by_cases hb:(Finset.univ.filter (fun j:Fin n=>(x j:ℝ) ≤ b)).Nonempty
      · rw [dif_pos hb]
        have hn:0<n:=by obtain ⟨i,hi⟩:=hb; exact Nat.zero_lt_of_lt i.isLt
        rw [dif_pos hn]
        exact hz (by change 0 ≤ _; omega)
      · rw [dif_neg hb]
  · intro i
    unfold monotoneExtend
    dsimp
    have hn:(Finset.univ.filter (fun j:Fin n=>(x j:ℝ)  ≤  (x i:ℝ))).Nonempty:=
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
    rw [dif_pos hn]
    congr 1
    apply le_antisymm
    · have hmem:=Finset.mem_filter.mp (Finset.max'_mem _ hn)
      exact hx.le_iff_le.mp (by exact_mod_cast hmem.2)
    · apply Finset.le_max'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩

lemma monotone_of_interp {n:ℕ} {x:QV n} (hx:StrictMono x) {z:V n}
    (h:Interpolable 1 x z) : Monotone z := by
  obtain ⟨f,hf,he⟩:=h
  rw [KMonotone,if_pos rfl] at hf
  intro i j hij
  rw [←he i,←he j]
  exact hf (by exact_mod_cast hx.monotone hij)

def qinversions {n:ℕ} (y:QV n) : Finset ℚ :=
  insert 0 (((Finset.univ:Finset (Fin n×Fin n)).filter (fun p=>p.1  ≤  p.2)).image (fun p=>y p.1-y p.2))

def qgap {n:ℕ} (y:QV n) : ℚ := (qinversions y).max' (by unfold qinversions; simp) / 2

lemma qgap_nonneg {n:ℕ} (y:QV n) : 0  ≤  qgap y := by
  unfold qgap
  have h:0  ≤  (qinversions y).max' (by unfold qinversions; simp):=by
    apply Finset.le_max'; unfold qinversions; simp
  positivity

lemma qgap_ge {n:ℕ} (y:QV n) {i j:Fin n} (hij:i  ≤  j) : y i-y j  ≤  2*qgap y := by
  unfold qgap
  have h:y i-y j  ≤  (qinversions y).max' (by unfold qinversions; simp):=by
    apply Finset.le_max'
    unfold qinversions
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
  linarith

def prefixSet {n:ℕ} (i:Fin n) : Finset (Fin n) := Finset.univ.filter (fun j=>j  ≤  i)
lemma prefixSet_nonempty {n:ℕ} (i:Fin n) : (prefixSet i).Nonempty :=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
lemma image_prefixSet_nonempty {n:ℕ} (y:QV n) (i:Fin n) :
    ((prefixSet i).image (fun j=>y j-qgap y)).Nonempty :=
  (prefixSet_nonempty i).image _

def qcorrected {n:ℕ} (y:QV n) (i:Fin n) : ℚ :=
  ((prefixSet i).image (fun j=>y j-qgap y)).max' (image_prefixSet_nonempty y i)

lemma qcorrected_monotone {n:ℕ} (y:QV n) : Monotone (qcorrected y) := by
  intro i j hij
  unfold qcorrected
  apply Finset.le_max'
  have hmem:=Finset.max'_mem _ (image_prefixSet_nonempty y i)
  obtain ⟨l,hl,he⟩:=Finset.mem_image.mp hmem
  exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,((Finset.mem_filter.mp hl).2).trans hij⟩,he⟩

lemma qcorrected_close {n:ℕ} (y:QV n) (i:Fin n) :
    |qcorrected y i-y i|  ≤  qgap y := by
  rw [abs_le]
  constructor
  · have h:y i-qgap y  ≤  qcorrected y i:=by
      unfold qcorrected
      apply Finset.le_max'
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩,rfl⟩
    linarith
  · have hmem:=Finset.max'_mem _ (image_prefixSet_nonempty y i)
    obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hmem
    have h:=qgap_ge y (Finset.mem_filter.mp hj).2
    change y j-qgap y=qcorrected y i at he
    linarith

/-- Exact order-one distance, with an explicitly constructed feasible height
vector (prefixSet maxima) and proof of the optimal lower bound. -/
theorem order_one_distance {n:ℕ} {x:QV n} (hx:StrictMono x) (y:QV n) :
    delta 1 x (rvec y)=(qgap y:ℝ) := by
  let z:=rvec (qcorrected y)
  have hzM:Monotone z:=fun i j hij=>by
    change (qcorrected y i:ℝ) ≤ (qcorrected y j:ℝ)
    exact_mod_cast qcorrected_monotone y hij
  have hz: z∈heights 1 x:=monotone_extend hx hzM
  have hg:0  ≤  (qgap y:ℝ):=by exact_mod_cast qgap_nonneg y
  unfold delta
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem hz).trans
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hg]
    intro i
    change |(y i:ℝ)-(qcorrected y i:ℝ)|  ≤  _
    rw [abs_sub_comm]
    exact_mod_cast qcorrected_close y i
  · apply (Metric.le_infDist ⟨z,hz⟩).mpr
    intro w hw
    let d:=dist (rvec y) w
    have hd:0  ≤  d:=dist_nonneg
    have hwM:=monotone_of_interp hx hw
    have hnorm: ∀ i:Fin n, |(y i:ℝ)-w i|  ≤  d := by
      intro i
      simpa [d,dist_eq_norm,Real.norm_eq_abs,rvec] using norm_le_pi_norm (rvec y-w) i
    have hmax:=Finset.max'_mem (qinversions y) (by unfold qinversions; simp)
    rcases Finset.mem_insert.mp hmax with hzero|hmem
    · unfold qgap
      rw [hzero]
      push_cast
      simpa using hd
    · obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hmem
      have hpord:= (Finset.mem_filter.mp hp).2
      have h1: (y p.1:ℝ)-w p.1  ≤  d := (le_abs_self _).trans (hnorm p.1)
      have h2: w p.2-(y p.2:ℝ)  ≤  d := by
        rw [←neg_sub]
        exact (neg_le_abs _).trans (hnorm p.2)
      have hmon:=hwM hpord
      unfold qgap
      rw [←hEq]
      push_cast
      linarith

/-- Explicit known elementary low-degree interpolation fact, not the new
algorithm: ordinary polynomial interpolation yields a k-monotone polynomial
whenever k is at least the number of distinct nodes and k≥2. -/
def KnownPolynomialInterpolation : Prop :=
  ∀ (n k:ℕ) (x:QV n) (y:V n), StrictMono x → 2  ≤  k → n  ≤  k → Interpolable k x y

lemma large_order_distance (P:KnownPolynomialInterpolation) {n k:ℕ} {x:QV n}
    (hx:StrictMono x) (hk:2  ≤  k) (hn:n  ≤  k) (y:V n) : delta k x y=0 := by
  unfold delta
  exact Metric.infDist_zero_of_mem (P n k x y hx hk hn)

/-- The final YES/NO margin is based on strict positive distance for NO and
actual feasible heights for YES, not a decision at the boundary. -/
def ValidAnswer {n:ℕ} (k:ℕ) (x:QV n) (y:V n) (eps:ℝ) (ans:Bool) : Prop :=
  (ans=false→¬Interpolable k x y) ∧
  (ans=true→∃ z:V n, Interpolable k x z ∧ ∀ i, |z i-y i|  ≤  eps)

def decision (q eps:ℚ) : Bool := decide (q  ≤  eps/2)

theorem decision_correct {n k:ℕ} {x:QV n} {y:V n} {eps q:ℚ}
    (heps:0<eps) (hC:(heights k x).Nonempty)
    (happrox: |(q:ℝ)-delta k x y|  ≤  (eps:ℝ)/4) :
    ValidAnswer k x y eps (decision q eps) := by
  have he:0<(eps:ℝ):=by exact_mod_cast heps
  rw [abs_le] at happrox
  constructor
  · intro hfalse hy
    have hq : eps/2<q:=by simpa [decision,not_le] using hfalse
    have hqR:(eps:ℝ)/2<(q:ℝ):=by exact_mod_cast hq
    have hd:delta k x y=0:=Metric.infDist_zero_of_mem hy
    linarith [happrox.2]
  · intro htrue
    have hq:q  ≤  eps/2:=by simpa [decision] using htrue
    have hqR:(q:ℝ)  ≤  (eps:ℝ)/2:=by exact_mod_cast hq
    have hd:delta k x y<(eps:ℝ):=by linarith [happrox.1]
    obtain ⟨z,hz,hzdist⟩:= (Metric.infDist_lt_iff hC).mp hd
    refine ⟨z,hz,fun i=>?_⟩
    have hnorm:‖z-y‖<(eps:ℝ):=by rw [dist_comm,dist_eq_norm] at hzdist; exact hzdist
    have hcoord: |(z-y) i|  ≤  ‖z-y‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z-y) i
    exact hcoord.trans hnorm.le

lemma inconsistent_duplicate {n k:ℕ} {x:QV n} {y:V n} {i j:Fin n}
    (hx:x i=x j) (hy:y i≠y j) : ¬Interpolable k x y := by
  rintro ⟨f,hf,he⟩
  exact hy (by rw [←he i,←he j,hx])

#print axioms order_one_distance
#print axioms decision_correct
end CMP
