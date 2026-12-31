import Body
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Metric
open scoped BigOperators
namespace CMP

def Hcone {m k:ℕ} (x:QV (m+k)) : Set (V (m+k)) :=
    tv (rmat (D x)) '' Acone x

def reconstruct {m k:ℕ} (x:QV (m+k)) (c:V (m+k)) : V m :=
    mv (rmat (invT x)) (first (k:=k) c)

lemma continuous_reconstruct {m k:ℕ} (x:QV (m+k)) : Continuous (reconstruct x) :=
    (continuous_mv _).comp continuous_first

lemma mem_H_iff {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) {c:V (m+k)} :
    c∈Hcone x ↔ c=tv (rmat (D x)) (reconstruct x c) ∧ reconstruct x c∈Acone x := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    simp only [reconstruct,invT_left_inverse hx hk]
    exact ⟨trivial,ha⟩
  · rintro ⟨he,ha⟩
    exact ⟨reconstruct x c,ha,he.symm⟩

lemma closed_H {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:0<k) : IsClosed (Hcone x) := by
  have he:Hcone x={c|c=tv (rmat (D x)) (reconstruct x c)}∩(reconstruct x) ⁻¹' Acone x := by
    ext c; exact mem_H_iff hx hk
  rw [he]
  exact (isClosed_eq continuous_id ((continuous_tv _).comp (continuous_reconstruct x))).inter
    ((closed_A x).preimage (continuous_reconstruct x))

lemma zero_mem_H {m k:ℕ} (x:QV (m+k)) : (0:V (m+k))∈Hcone x :=
    ⟨0,zero_mem_A x,tv_zero _⟩

lemma H_add {m k:ℕ} {x:QV (m+k)} {a b:V (m+k)} (ha:a∈Hcone x) (hb:b∈Hcone x) :
    a+b∈Hcone x := by
  obtain ⟨a',ha',rfl⟩:=ha
  obtain ⟨b',hb',rfl⟩:=hb
  exact ⟨a'+b',A_add ha' hb',tv_add _ _ _⟩

lemma H_smul {m k:ℕ} {x:QV (m+k)} {a:V (m+k)} (ha:a∈Hcone x) {s:ℝ} (hs:0 ≤ s) :
    s•a∈Hcone x := by
  obtain ⟨a',ha',rfl⟩:=ha
  exact ⟨s•a',A_smul ha' hs,tv_smul _ _ _⟩

lemma convex_H {m k:ℕ} (x:QV (m+k)) : Convex ℝ (Hcone x) := by
  intro a ha b hb s t hs ht hst
  exact H_add (H_smul ha hs) (H_smul hb ht)

def dual {n:ℕ} (C:Set (V n)) : Set (V n) := {c|∀ z∈C,0 ≤ dot c z}

lemma heights_eq_dual_H {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) : heights k x=dual (Hcone x) := by
  ext y
  rw [heights,mem_setOf_eq,scaled_characterization hx hKS]
  constructor
  · intro h c hc
    obtain ⟨a,ha,rfl⟩:=hc
    rw [dot_comm]
    exact h a ha
  · intro h a ha
    have hh:=h (tv (rmat (D x)) a) ⟨a,ha,rfl⟩
    simpa [dot_comm] using hh

lemma zero_mem_dual {n:ℕ} (C:Set (V n)) : (0:V n)∈dual C := by intro z hz; simp

lemma dual_smul {n:ℕ} {C:Set (V n)} {a:V n} (ha:a∈dual C) {s:ℝ} (hs:0 ≤ s) :
    s•a∈dual C := by intro z hz; rw [smul_dot]; exact mul_nonneg hs (ha z hz)

lemma dual_add {n:ℕ} {C:Set (V n)} {a b:V n} (ha:a∈dual C) (hb:b∈dual C) :
    a+b∈dual C := by intro z hz; rw [add_dot]; exact add_nonneg (ha z hz) (hb z hz)

lemma convex_dual {n:ℕ} (C:Set (V n)) : Convex ℝ (dual C) := by
  intro a ha b hb s t hs ht hst
  exact dual_add (dual_smul ha hs) (dual_smul hb ht)

lemma zero_mem_heights {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) : (0:V (m+k))∈heights k x := by
  rw [heights_eq_dual_H hx hKS]
  exact zero_mem_dual _

lemma heights_smul {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) {v:V (m+k)} (hv:v∈heights k x) {s:ℝ} (hs:0 ≤ s) :
    s•v∈heights k x := by
  rw [heights_eq_dual_H hx hKS] at hv ⊢
  exact dual_smul hv hs

lemma convex_heights {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) : Convex ℝ (heights k x) := by
  rw [heights_eq_dual_H hx hKS]
  exact convex_dual _

/-- A linear functional bounded below on a cone is nonnegative on it. -/
lemma cone_function_nonneg {n:ℕ} {C:Set (V n)} (f:StrongDual ℝ (V n)) {u:ℝ}
    (hf:∀ c∈C,u ≤ f c)
    (hsmul:∀ c∈C,∀ s:ℝ,0 ≤ s→s•c∈C) :
    ∀ c∈C,0 ≤ f c := by
  intro c hc
  by_contra! hneg
  let s:= (|u|+1)/(-f c)
  have hs:0 ≤ s := by dsimp [s]; exact div_nonneg (by positivity) (by linarith)
  have h:=hf (s•c) (hsmul c hc s hs)
  rw [map_smul,smul_eq_mul] at h
  have he:s*f c=-(|u|+1):=by
    dsimp [s]
    field_simp [ne_of_lt hneg]
  rw [he] at h
  linarith [neg_abs_le u]

/-- Prove the exact positive dual identity from closedness of H and
finite-dimensional separation; no assumption that the new H is already a
dual cone. -/
theorem dual_H_identity {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) : dual (heights k x)=Hcone x := by
  ext c
  constructor
  · intro hc
    by_contra hnot
    obtain ⟨f,u,hf,hu⟩:=geometric_hahn_banach_point_closed (convex_H x) (closed_H hx hk) hnot
    have hu0:u<0 := by simpa using hu 0 (zero_mem_H x)
    have hpos:=cone_function_nonneg f (fun b hb=>(hu b hb).le) (fun b hb s hs=>H_smul hb hs)
    obtain ⟨z,hz⟩:=linear_function_rep f
    have hzC:z∈heights k x := by
      rw [heights_eq_dual_H hx hKS]
      intro b hb
      rw [←hz]
      exact hpos b hb
    have hzc:=hc z hzC
    rw [dot_comm c z,←hz] at hzc
    linarith
  · intro hc z hz
    rw [heights_eq_dual_H hx hKS] at hz
    rw [dot_comm]
    exact hz c hc

def objective {m k:ℕ} (x:QV (m+k)) (y:V (m+k)) (a:V m) : ℝ :=
    -dot (mv (rmat (D x)) y) a

def delta {n:ℕ} (k:ℕ) (x:QV n) (y:V n) : ℝ :=
    Metric.infDist y (heights k x)

lemma objective_eq {m k:ℕ} (x:QV (m+k)) (y:V (m+k)) (a:V m) :
    objective x y a= -dot (tv (rmat (D x)) a) y := by
  rw [objective,transpose_dot,dot_comm]

lemma objective_lower {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) (y:V (m+k)) {a:V m} (ha:a∈K x) :
    objective x y a ≤ delta k x y := by
  unfold delta
  apply (Metric.le_infDist ⟨0,zero_mem_heights hx hKS⟩).2
  intro z hz
  let c:=tv (rmat (D x)) a
  have hzc:0 ≤ dot c z := (scaled_characterization hx hKS z).1 hz a ha.1
  rw [objective_eq]
  calc
    _  ≤  dot c (z-y) := by rw [dot_sub]; linarith
    _  ≤  |dot c (z-y)| := le_abs_self _
    _  ≤  l1 c*‖z-y‖:=dot_abs_bound _ _
    _  ≤  ‖z-y‖:=by simpa using mul_le_mul_of_nonneg_right ha.2 (norm_nonneg (z-y))
    _ = dist y z := by rw [dist_comm,dist_eq_norm]

lemma continuous_objective {m k:ℕ} (x:QV (m+k)) (y:V (m+k)) : Continuous (objective x y) :=
  (continuous_dot_right _).neg

/-- Exact normalized optimization identity, proving the novel distance
formulation rather than assuming a separation/optimization bridge. -/
theorem distance_max {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    (hKS:KnownKS hk x) (y:V (m+k)) :
    ∃ a∈K x, objective x y a=delta k x y ∧ ∀ b∈K x,objective x y b ≤ objective x y a := by
  obtain ⟨a,ha,hmax⟩:=(isCompact_K hx (hk:=hk)).exists_isMaxOn ⟨0,zero_mem_K x⟩
    (continuous_objective x y).continuousOn
  have hmax0:0 ≤ objective x y a := by
    have h:=hmax (zero_mem_K x)
    simpa [objective] using h
  refine ⟨a,ha,le_antisymm (objective_lower hx hKS y ha) ?_,fun b hb=>hmax hb⟩
  by_contra! hlt
  let d:=delta k x y
  let v:=objective x y a
  let r:ℝ:=(d+v)/2
  have hr:0<r:=by dsimp [r,d,v]; linarith
  have hvr:v<r:=by dsimp [r,d,v]; linarith
  have hrd:r<d:=by dsimp [r,d,v]; linarith
  have hdisj:Disjoint (ball y r) (heights k x) := by
    rw [Set.disjoint_left]
    intro z hzball hzC
    have hd:=Metric.infDist_le_dist_of_mem (x:=y) hzC
    have hh:=Metric.mem_ball.mp hzball
    rw [dist_comm] at hh
    change d ≤ dist y z at hd
    linarith
  obtain ⟨f,u,hf,hu⟩:=geometric_hahn_banach_open (convex_ball y r) isOpen_ball
    (convex_heights hx hKS) hdisj
  obtain ⟨c,hc⟩:=linear_function_rep f
  have hu0:u ≤ 0:=by simpa using hu 0 (zero_mem_heights hx hKS)
  have hcy : dot c y<0:=by rw [←hc]; exact (hf y (mem_ball_self hr)).trans_le hu0
  have hcne:c≠0:=by
    intro hz; rw [hz,zero_dot] at hcy; exact lt_irrefl _ hcy
  have hc1:0<l1 c := lt_of_le_of_ne (l1_nonneg c) (fun h=>(hcne ((l1_eq_zero_iff c).mp h.symm)))
  have hpos:=cone_function_nonneg f hu (fun z hz s hs=>heights_smul hx hKS hz hs)
  have hcDual:c∈dual (heights k x) := by
    intro z hz; rw [←hc]; exact hpos z hz
  rw [dual_H_identity hx hKS] at hcDual
  obtain ⟨b,hb,hbeq⟩:=hcDual
  let b':V m:=(1/l1 c)•b
  have hb'A:b'∈Acone x:=A_smul hb (by positivity)
  have htv:tv (rmat (D x)) b'=(1/l1 c)•c:=by
    unfold b'; rw [tv_smul,hbeq]
  have hb'K:b'∈K x:=by
    refine ⟨hb'A,?_⟩
    rw [htv,l1_smul,abs_of_pos (by positivity : 0<1/l1 c)]
    field_simp
    exact le_rfl
  let s:ℝ:=(v+r)/2
  have hsv:v<s:=by dsimp [s]; linarith
  have hslt:s<r:=by dsimp [s]; linarith
  have hs0:0 ≤ s:=by linarith
  let signc:V (m+k):=fun i=>sgn (c i)
  have hball:y+s•signc∈ball y r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he:y+s•signc-y=s•signc:=by abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
    exact (show s*‖signc‖ ≤ s by simpa [signc,mul_one] using mul_le_mul_of_nonneg_left (sign_norm c) hs0).trans_lt hslt
  have hsep:dot c (y+s•signc)<0:=by rw [←hc]; exact (hf _ hball).trans_le hu0
  rw [dot_add,dot_smul,dot_sign] at hsep
  have hmaxb:objective x y b' ≤ objective x y a := hmax hb'K
  have hobj:objective x y b'= -dot c y/l1 c := by
    rw [objective_eq,htv,smul_dot]
    ring
  rw [hobj] at hmaxb
  have hsbound : s < -dot c y/l1 c := (lt_div_iff₀ hc1).mpr (by linarith)
  change _ ≤ v at hmaxb
  linarith

#print axioms dual_H_identity
#print axioms distance_max
end CMP
