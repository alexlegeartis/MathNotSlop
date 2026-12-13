import EndpointGeometry
open Set
namespace Alexander

def joinedSegments (r s u v : ℝ) : Set Plane :=
   {w | w ∈ disk (0,u) r ∧ 0≤w.2} ∪ {w | w ∈ disk (0,v) s ∧ w.2≤0}

/-- The standard arc-length rule for two opposed circular segments
    with the same nondegenerate horizontal chord. -/
def JoinedSegmentsRule (per : Set Plane → ℝ) : Prop :=
  ∀ r s u v : ℝ, 0<r → 0<s → 0≤u → u<r → 0≤v → v<s → u≤v →
    r^2-u^2=s^2-v^2 →
    per (joinedSegments r s u v) =
      (Real.pi+2*Real.arcsin (u/r))*r + (Real.pi-2*Real.arcsin (v/s))*s

theorem cap_image_joined {R h : ℝ} (hh : 0≤h) (hhR : h≤R) (hR : R≤1) :
    normalize (0,-h) 0 1 '' ballHull (cap R h) = joinedSegments R 1 h (spindleHeight R h) := by
  rw [cap_ballHull_eq hh hhR hR,image_union]
  have F (x : Plane) : normalize (0,-h) 0 1 x = (x.1,x.2+h) := by simp [normalize,sub_neg_eq_add]
  ext w
  simp only [mem_union,mem_image,cap,lowerCap,mem_ofPred_eq,joinedSegments,F]
  constructor
  · rintro (⟨x, ⟨hx,hy⟩, rfl⟩ | ⟨x, ⟨hy,hx⟩, rfl⟩)
    · left
      refine ⟨?_,by change 0≤x.2+h; linarith⟩
      change distSq (x.1,x.2+h) (0,h)≤R^2
      change distSq x (0,0)≤R^2 at hx
      simpa [distSq] using hx
    · right
      refine ⟨?_,by change x.2+h≤0; linarith⟩
      change distSq (x.1,x.2+h) (0,spindleHeight R h)≤1^2
      change distSq x (0,spindleHeight R h-h)≤1^2 at hx
      simp only [distSq] at hx ⊢
      linarith only [hx,show (x.2+h-spindleHeight R h)^2=(x.2-(spindleHeight R h-h))^2 by ring]
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · left
      refine ⟨(w.1,w.2-h),⟨?_,by change -h≤w.2-h; linarith⟩,?_⟩
      · change distSq (w.1,w.2-h) (0,0)≤R^2
        change distSq w (0,h)≤R^2 at hx
        simpa [distSq] using hx
      · simp
    · right
      refine ⟨(w.1,w.2-h),⟨by change w.2-h≤ -h; linarith,?_⟩,?_⟩
      · change distSq (w.1,w.2-h) (0,spindleHeight R h-h)≤1^2
        change distSq w (0,spindleHeight R h)≤1^2 at hx
        simp only [distSq] at hx ⊢
        linarith only [hx,show (w.2-h-(spindleHeight R h-h))^2=(w.2-spindleHeight R h)^2 by ring]
      · simp

theorem cap_perimeter (per : Set Plane → ℝ) (rule : JoinedSegmentsRule per)
    (inv : ∀ q a b S, a^2+b^2=1 → per (normalize q a b '' S)=per S)
    {R k : ℝ} (hR : 0<R) (hR₁ : R≤1) (hk : 0≤k) (hk₁ : k<1) :
    per (ballHull (cap R (k*R))) =
       (Real.pi+2*Real.arcsin k)*R + 2*Real.arcsin (c k*R) := by
  let h := k*R
  have hh : 0≤h := mul_nonneg hk hR.le
  have hlt : h<R := by dsimp [h]; simpa using mul_lt_mul_of_pos_right hk₁ hR
  have hHR := hlt.le
  obtain ⟨hd,hv,horder⟩ := square_id hh hHR hR₁
  have hv₀ := Real.sqrt_nonneg (1-chord R h^2)
  change 0≤spindleHeight R h at hv₀
  have hchord : 0 < chord R h := Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.2 hlt) (show 0<R+h by linarith)])
  have hv₁ : spindleHeight R h<1 := (sq_lt_sq₀ hv₀ (by norm_num)).1 (by rw [hv]; nlinarith [sq_pos_of_pos hchord])
  rw [← inv (0,-h) 0 1 (ballHull (cap R h)) (by norm_num),cap_image_joined hh hHR hR₁]
  rw [rule R 1 h (spindleHeight R h) hR (by norm_num) hh hlt hv₀ hv₁ horder (by rw [hv,hd]; ring)]
  have HC : chord R h = c k*R := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR.le)).1
    change chord R h ^ 2 = (c k*R)^2
    rw [hd,mul_pow (c k) R,show c k^2=1-k^2 from Real.sq_sqrt (by nlinarith [hk,hk₁])]
    dsimp [h]; ring
  have HV : chord R h = c (spindleHeight R h) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
    change chord R h ^ 2 = (c (spindleHeight R h))^2
    rw [show (c (spindleHeight R h))^2=1-spindleHeight R h^2 from Real.sq_sqrt (by nlinarith [hv₀,hv₁]),hv]
    ring
  have H := arcsin_comp_c (spindleHeight R h) hv₀
  rw [← HV,HC] at H
  rw [show h/R=k by dsimp [h]; exact mul_div_cancel_right₀ _ hR.ne']
  simp only [div_one,mul_one]
  linarith only [H]

theorem supported_compare (per : Set Plane → ℝ) (rule : JoinedSegmentsRule per)
    (inv : ∀ q a b S, a^2+b^2=1 → per (normalize q a b '' S)=per S)
    (mono : BoundedPerimeterMono per)
    {R k a b : ℝ} (hR : 0<R) (hR₁ : R≤1) (hk : 0≤k) (hk₁ : k<1)
    (hab : a^2+b^2=1) (q e : Plane) (X Y : Set Plane)
    (hY : Y⊆disk q R) (he : e ∈ disk q (k*R))
    (hs : ∀ x∈Y, a*(e.1-q.1)+b*(e.2-q.2)≤a*(x.1-q.1)+b*(x.2-q.2))
    (hSquare : 8*Real.arcsin (p*R) ≤ per (ballHull X))
    (hcases : k=29/100 ∨ (k=2/5 ∧ 9/10≤R) ∨ (k=9/20 ∧ 99/100≤R)) :
    per (ballHull Y) ≤ per (ballHull X) := by
  have H := support_hull_to_cap hab q e Y hY he (mul_nonneg hk hR.le) hs
  have J := mono _ _ (0,0) R (ballHull_of_subset hR.le hR₁ (fun x hx => hx.1)) H
  rw [inv q a b (ballHull Y) hab,cap_perimeter per rule inv hR hR₁ hk hk₁] at J
  have D : 0≤capDiff R k := by
    rcases hcases with h | ⟨h,hR₀⟩ | ⟨h,hR₀⟩
    · rw [h]; exact cap29 hR.le hR₁
    · rw [h]; exact cap40 hR₀ hR₁
    · rw [h]; exact cap45 hR₀ hR₁
  unfold capDiff at D
  linarith

#print axioms cap_perimeter
#print axioms supported_compare
end Alexander
