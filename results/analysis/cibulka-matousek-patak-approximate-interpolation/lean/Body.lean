import Source
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset
open scoped BigOperators
namespace CMP

def K {m k:ℕ} (x:QV (m+k)) : Set (V m) :=
    {a|a ∈ Acone x ∧ l1 (tv (rmat (D x)) a) ≤ 1}

lemma zero_mem_A {m k:ℕ} (x:QV (m+k)) : (0:V m)∈Acone x := by
  intro t; simp

lemma zero_mem_K {m k:ℕ} (x:QV (m+k)) : (0:V m)∈K x := by
  exact ⟨zero_mem_A x,by simp [l1]⟩

lemma A_add {m k:ℕ} {x:QV (m+k)} {a b:V m} (ha:a∈Acone x) (hb:b∈Acone x) :
    a+b∈Acone x := by
  intro t
  rw [add_dot]
  exact add_nonneg (ha t) (hb t)

lemma A_smul {m k:ℕ} {x:QV (m+k)} {a:V m} (ha:a∈Acone x) {s:ℝ} (hs:0 ≤ s) :
    s•a∈Acone x := by
  intro t
  rw [smul_dot]
  exact mul_nonneg hs (ha t)

lemma convex_A {m k:ℕ} (x:QV (m+k)) : Convex ℝ (Acone x) := by
  intro a ha b hb s t hs ht hst
  exact A_add (A_smul ha hs) (A_smul hb ht)

lemma closed_A {m k:ℕ} (x:QV (m+k)) : IsClosed (Acone x) := by
  have he:Acone x=⋂ t:ℝ,{a|0 ≤ dot a (spline x t)} := by ext a; simp [Acone]
  rw [he]
  exact isClosed_iInter fun t=>isClosed_le continuous_const (continuous_dot_left _)

lemma convex_K {m k:ℕ} (x:QV (m+k)) : Convex ℝ (K x) := by
  intro a ha b hb s t hs ht hst
  refine ⟨(convex_A x) ha.1 hb.1 hs ht hst,?_⟩
  rw [tv_add,tv_smul,tv_smul]
  have h := l1_add_le (s•tv (rmat (D x)) a) (t•tv (rmat (D x)) b)
  rw [l1_smul,l1_smul,abs_of_nonneg hs,abs_of_nonneg ht] at h
  have h1:=mul_le_mul_of_nonneg_left ha.2 hs
  have h2:=mul_le_mul_of_nonneg_left hb.2 ht
  linarith

lemma closed_K {m k:ℕ} (x:QV (m+k)) : IsClosed (K x) :=
  (closed_A x).inter (isClosed_le (continuous_l1.comp (continuous_tv _)) continuous_const)

def Uq {m k:ℕ} (x:QV (m+k)) : ℚ := 1+∑ i,∑ j, |D x i j|
def rhoq {m k:ℕ} (x:QV (m+k)) : ℚ := 1/(4*Uq x)
def centerq {m k:ℕ} (x:QV (m+k)) : QV m := fun _=>2*rhoq x

lemma Uq_pos {m k:ℕ} (x:QV (m+k)) : 0<Uq x := by
  unfold Uq
  have h:0 ≤ ∑ i:Fin m,∑ j:Fin (m+k),|D x i j| :=
    Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
  linarith

lemma rhoq_pos {m k:ℕ} (x:QV (m+k)) : 0<rhoq x := by unfold rhoq; positivity [Uq_pos x]

lemma Uq_real {m k:ℕ} (x:QV (m+k)) :
    (Uq x:ℝ)=1+∑ i,∑ j, |rmat (D x) i j| := by
  unfold Uq rmat
  push_cast
  rfl

lemma center_real {m k:ℕ} (x:QV (m+k)) (i:Fin m) :
    rvec (centerq x) i=2*(rhoq x:ℝ) := by unfold rvec centerq; push_cast; ring

lemma rhoq_mul {m k:ℕ} (x:QV (m+k)) :
    (rhoq x:ℝ)*(Uq x:ℝ)=1/4 := by
  unfold rhoq
  push_cast
  have h : (Uq x:ℝ)≠0 := by exact_mod_cast (Uq_pos x).ne'
  field_simp

lemma tv_l1_bound {m n:ℕ} (D:Fin m→Fin n→ℝ) (a:V m) {b:ℝ} (hb:0 ≤ b)
    (ha:∀ i, |a i| ≤ b) :
    l1 (tv D a) ≤ b*(∑ i,∑ j, |D i j|) := by
  unfold l1 tv
  calc
    _  ≤  ∑ j,∑ i, |D i j*a i| := Finset.sum_le_sum fun j _=>Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j,∑ i, |D i j| * |a i| := by simp [abs_mul]
    _  ≤  ∑ j,∑ i, |D i j| * b := Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun i _=>
      mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.mul_sum,mul_comm]

/-- The explicit center has a full sup-norm ball (hence also the required
Euclidean ball) of radius rho=1/(4U) in the normalized spline body. -/
theorem inner_ball {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k} (hKS:KnownKS hk x)
    {a:V m} (ha:‖a-rvec (centerq x)‖ ≤ (rhoq x:ℝ)) : a∈K x := by
  have hr:0<(rhoq x:ℝ):=by exact_mod_cast rhoq_pos x
  have hcoord:∀ i, (rhoq x:ℝ) ≤ a i ∧ a i ≤ 3*(rhoq x:ℝ) := by
    intro i
    have hh : |(a-rvec (centerq x)) i| ≤ (rhoq x:ℝ)  := (show |(a-rvec (centerq x)) i| ≤ ‖a-rvec (centerq x)‖ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (a-rvec (centerq x)) i).trans ha
    change |a i-rvec (centerq x) i| ≤ _ at hh
    rw [center_real,abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  refine ⟨?_,?_⟩
  · intro t
    exact Finset.sum_nonneg fun i _=>mul_nonneg (hr.le.trans (hcoord i).1) (spline_nonneg hx hKS i t)
  · have hl:=tv_l1_bound (rmat (D x)) a (show 0 ≤ 3*(rhoq x:ℝ) by positivity)
      (fun i=>by rw [abs_of_nonneg (hr.le.trans (hcoord i).1)]; exact (hcoord i).2)
    have hh:=rhoq_mul x
    rw [Uq_real] at hh
    nlinarith

def invMax {m k:ℕ} (x:QV (m+k)) : ℚ :=
    (insert 0 ((Finset.univ:Finset (Fin m×Fin m)).image (fun p=>|invT x p.1 p.2|))).max'
      (by simp)

lemma invMax_nonneg {m k:ℕ} (x:QV (m+k)) : 0 ≤ invMax x := by
  unfold invMax
  apply Finset.le_max'
  simp

lemma invMax_ge {m k:ℕ} (x:QV (m+k)) (i j:Fin m) : |invT x i j| ≤ invMax x := by
  unfold invMax
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

def Rq {m k:ℕ} (x:QV (m+k)) : ℚ := (m:ℚ)*(1+invMax x)

lemma Rq_pos {m k:ℕ} {x:QV (m+k)} (hm:0<m) : 0<Rq x := by
  have h:(0:ℚ)<m:=by exact_mod_cast hm
  unfold Rq
  positivity [invMax_nonneg x]

lemma first_l1_le {m k:ℕ} (v:V (m+k)) : l1 (first (k:=k) v) ≤ l1 v := by
  have hleft:Function.Injective (left (m:=m) (k:=k)):=fun i j h=>Fin.ext (congrArg (fun j:Fin (m+k)=>(j:ℕ)) h)
  unfold l1 first
  calc
    _ = ∑ i ∈ Finset.univ.image (left (m:=m) (k:=k)), |v i| := by
      rw [Finset.sum_image (fun i _ j _ h=>hleft h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>abs_nonneg _)

lemma inverse_abs_bound {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k}
    {a:V m} (ha:a∈K x) (i:Fin m) : |a i| ≤ (invMax x:ℝ) := by
  have he:= congrArg (fun f:V m=>f i) (invT_left_inverse hx hk a)
  rw [←he]
  unfold mv dot
  calc
    _  ≤  ∑ j,|rmat (invT x) i j*first (k:=k) (tv (rmat (D x)) a) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j,|rmat (invT x) i j| * |first (k:=k) (tv (rmat (D x)) a) j|:=by simp [abs_mul]
    _  ≤  ∑ j,(invMax x:ℝ)*|first (k:=k) (tv (rmat (D x)) a) j|:=Finset.sum_le_sum fun j _=>
      mul_le_mul_of_nonneg_right (by unfold rmat; exact_mod_cast invMax_ge x i j) (abs_nonneg _)
    _ = (invMax x:ℝ)*l1 (first (k:=k) (tv (rmat (D x)) a)):=by rw [l1,Finset.mul_sum]
    _  ≤  _ := by
      have hl: l1 (first (k:=k) (tv (rmat (D x)) a)) ≤ 1 := (first_l1_le _).trans ha.2
      simpa using mul_le_mul_of_nonneg_left hl (show 0 ≤ (invMax x:ℝ) by exact_mod_cast invMax_nonneg x)

lemma K_sup_bound {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k} {a:V m}
    (ha:a∈K x) : ‖a‖ ≤ (invMax x:ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast invMax_nonneg x)]
  intro i; simpa [Real.norm_eq_abs] using inverse_abs_bound hx (hk:=hk) ha i

lemma isCompact_K {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k} : IsCompact (K x) := by
  apply (isCompact_closedBall (0:V m) (invMax x:ℝ)).of_isClosed_subset (closed_K x)
  intro a ha
  rw [Metric.mem_closedBall,dist_zero_right]
  exact K_sup_bound hx (hk:=hk) ha

/-- Euclidean radius bound in the note, written by squared norm to avoid
changing the underlying sup-norm topology. -/
theorem outer_ball {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) {hk:0<k} (hm:0<m)
    {a:V m} (ha:a∈K x) :
    ∑ i,a i^2 ≤ (Rq x:ℝ)^2 := by
  have hM:0 ≤ (invMax x:ℝ):=by exact_mod_cast invMax_nonneg x
  have hb : ∀ i, a i^2 ≤ (invMax x:ℝ)^2 := fun i=> by
    rw [←sq_abs (a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (inverse_abs_bound hx (hk:=hk) ha i) 2
  calc
    _  ≤  ∑ _i:Fin m,(invMax x:ℝ)^2 := Finset.sum_le_sum fun i _=>hb i
    _ = (m:ℝ)*(invMax x:ℝ)^2 := by simp
    _  ≤  (Rq x:ℝ)^2 := by
      unfold Rq
      push_cast
      have hmR:1 ≤ (m:ℝ):=by exact_mod_cast hm
      have hm2:(m:ℝ) ≤ (m:ℝ)^2:=by nlinarith
      have hs:(invMax x:ℝ)^2 ≤ (1+(invMax x:ℝ))^2:=by nlinarith
      calc
        _ ≤ (m:ℝ)^2 * (invMax x:ℝ)^2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
        _ ≤ (m:ℝ)^2 * (1+(invMax x:ℝ))^2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = _ := by ring

#print axioms inner_ball
#print axioms inverse_abs_bound
#print axioms outer_ball
end CMP
