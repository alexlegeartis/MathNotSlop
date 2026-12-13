import ScalarEndpoint
open Set
namespace Alexander

abbrev Plane := ℝ × ℝ
def distSq (v w : Plane) := (v.1-w.1)^2+(v.2-w.2)^2
def disk (w : Plane) (r : ℝ) : Set Plane := {v | distSq v w ≤ r^2}
def ballHull (S : Set Plane) : Set Plane := {v | ∀ w : Plane, S ⊆ disk w 1 → v ∈ disk w 1}
noncomputable def cap (R h : ℝ) : Set Plane := {v | v ∈ disk (0,0) R ∧ -h ≤ v.2}
noncomputable def chord (R h : ℝ) : ℝ := Real.sqrt (R^2-h^2)
noncomputable def spindleHeight (R h : ℝ) : ℝ := Real.sqrt (1-chord R h ^ 2)
noncomputable def lowerCap (R h : ℝ) : Set Plane :=
  {v | v.2 ≤ -h ∧ v ∈ disk (0, spindleHeight R h-h) 1}

theorem square_id {R h : ℝ} (hh : 0 ≤ h) (hhR : h ≤ R) (hR : R ≤ 1) :
    chord R h ^2 = R^2-h^2 ∧ spindleHeight R h ^2 = 1 - chord R h ^2 ∧
      h ≤ spindleHeight R h := by
  have hn : 0 ≤ R^2-h^2 := by nlinarith
  have he : chord R h ^2 = R^2-h^2 := Real.sq_sqrt hn
  have hs : spindleHeight R h ^2 = 1-chord R h ^2 := Real.sq_sqrt (by rw [he]; nlinarith)
  refine ⟨he,hs,(sq_le_sq₀ hh (Real.sqrt_nonneg _)).1 ?_⟩
  change h ^ 2 ≤ spindleHeight R h ^ 2
  rw [hs,he]
  nlinarith

theorem upper_cap_disk {R h : ℝ} (hh : 0 ≤ h) (hhR : h ≤ R) (hR : R ≤ 1) :
    cap R h ⊆ disk (0,spindleHeight R h-h) 1 := by
  intro v hv
  obtain ⟨hd,hs,hhS⟩ := square_id hh hhR hR
  change distSq v (0,0) ≤ R^2 ∧ -h≤v.2 at hv
  change distSq v (0,spindleHeight R h-h) ≤ 1^2
  simp only [distSq,sub_zero] at hv ⊢
  have h := mul_le_mul_of_nonneg_right hv.2 (sub_nonneg.2 hhS)
  nlinarith only [hv.1,hd,hs,h]

theorem chord_endpoints {R h : ℝ} (hh : 0≤h) (hhR : h≤R) (hR : R≤1) :
    (chord R h,-h) ∈ cap R h ∧ (-chord R h,-h) ∈ cap R h := by
  have heq := (square_id hh hhR hR).1
  constructor <;> change distSq _ (0,0) ≤ R^2 ∧ -h≤(-h) <;> refine ⟨?_,le_rfl⟩ <;>
    simp only [distSq,sub_zero,neg_sq] <;> linarith

theorem lower_cap_inside {R h : ℝ} (hh : 0≤h) (hhR : h≤R) (hR : R≤1) :
    lowerCap R h ⊆ ballHull (cap R h) := by
  intro v hv z hz
  obtain ⟨hd,hs,hhs⟩ := square_id hh hhR hR
  let d := chord R h
  let s := spindleHeight R h
  change s^2=1-d^2 at hs
  let X := v.1
  let Y := v.2+h
  let u := z.1
  let w := z.2+h
  have h₀ : Y≤0 := by
    have hh := hv.1
    change v.2 ≤ -h at hh
    dsimp [Y]; linarith
  have h₁ : X^2+(Y-s)^2≤1 := by
    have hzcap := hv.2
    change distSq v (0,s-h) ≤ 1^2 at hzcap
    simp only [distSq, sub_zero, one_pow] at hzcap
    convert hzcap using 1 <;> dsimp [X,Y] <;> ring
  obtain ⟨hplus,hminus⟩ := chord_endpoints hh hhR hR
  have A := hz hplus
  have B := hz hminus
  change distSq (d,-h) z ≤ 1^2 at A
  change distSq (-d,-h) z ≤ 1^2 at B
  have h₂ : u^2+w^2+d^2+2*d*|u|≤1 := by
    simp only [distSq,Prod.fst,Prod.snd,one_pow] at A B
    by_cases h : 0 ≤ u
    · rw [abs_of_nonneg h]
      dsimp [u,w]; nlinarith only [B]
    · rw [abs_of_neg (lt_of_not_ge h)]
      dsimp [u,w]; nlinarith only [A]
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hd₀ : 0≤d := Real.sqrt_nonneg _
  have hw : w≤s := by
    have H := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd₀) (abs_nonneg u)
    have W : w^2≤s^2 := by linarith [sq_nonneg u]
    by_contra! h
    exact (not_lt_of_ge W) (pow_lt_pow_left₀ h hs₀ (n := 2) (by decide))
  have hX : |X|≤d := by
    have H := mul_nonneg (neg_nonneg.2 h₀) hs₀
    have J : |X|^2≤d^2 := by rw [sq_abs]; nlinarith [sq_nonneg Y]
    exact (sq_le_sq₀ (abs_nonneg _) hd₀).1 J
  have hcross : -X*u ≤ d*|u| := by
    calc
      _ ≤ |(-X)*u| := le_abs_self _
      _ = |X| * |u| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right hX (abs_nonneg _)
  have hy := mul_le_mul_of_nonpos_left hw h₀
  change distSq v z ≤ 1^2
  simp only [distSq,one_pow]
  have H : (v.1-z.1)^2+(v.2-z.2)^2 = (X-u)^2+(Y-w)^2 := by
    dsimp [X,u,Y,w]; ring
  rw [H]
  nlinarith only [h₁,h₂,hs,hcross,hy]


theorem ballHull_of_subset {S : Set Plane} {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1)
    (hS : S ⊆ disk (0,0) R) : ballHull S ⊆ disk (0,0) R := by
  intro w hw
  change distSq w (0,0) ≤ R^2
  by_contra! h
  let n := Real.sqrt (w.1^2+w.2^2)
  have hn₂ : n^2=w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  have hn₀ : 0≤n := Real.sqrt_nonneg _
  have hn : R<n := (sq_lt_sq₀ hR₀ hn₀).1 (by
    simp only [distSq,sub_zero] at h
    linarith)
  have hnpos := hR₀.trans_lt hn
  let k := (1-R)/n
  have hk : 0≤k := div_nonneg (by linarith) hnpos.le
  have hkn : k*n = 1-R := div_mul_cancel₀ _ hnpos.ne'
  let z : Plane := (-k*w.1,-k*w.2)
  have H : S ⊆ disk z 1 := by
    intro v hv
    have H := hS hv
    change distSq v (0,0) ≤ R^2 at H
    simp only [distSq,sub_zero] at H
    have H₂ := mul_le_mul_of_nonneg_right H hn₀
    have H₃ := mul_le_mul_of_nonneg_right H₂ hn₀
    have hvd : v.1*w.1+v.2*w.2 ≤ R*n := by
      have hh : |v.1*w.1+v.2*w.2| ≤ R*n := by
        apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR₀ hn₀)).1
        rw [sq_abs,mul_pow,hn₂]
        calc
          _ ≤ (v.1^2+v.2^2)*(w.1^2+w.2^2) := by
            nlinarith only [sq_nonneg (v.1*w.2-v.2*w.1)]
          _ ≤ _ := mul_le_mul_of_nonneg_right H (by positivity)
      exact (le_abs_self _).trans hh
    change distSq v z ≤ 1^2
    have hi := mul_le_mul_of_nonneg_left hvd hk
    have hh : distSq v z =
        v.1^2+v.2^2+2*k*(v.1*w.1+v.2*w.2)+k^2*n^2 := by
      simp only [distSq,z,Prod.fst,Prod.snd,hn₂]
      ring
    rw [hh]
    have hiii : k^2*n^2=(1-R)^2 := by rw [← mul_pow,hkn]
    rw [hiii]
    calc
      _ ≤ R^2+2*R*(1-R)+(1-R)^2 := by
        nlinarith only [H,hi, congrArg (fun x : ℝ => R*x) hkn]
      _ = _ := by ring
  have H₁ := hw z H
  change distSq w z ≤ 1^2 at H₁
  have H₂ : distSq w z = ((1+k)*n)^2 := by
    simp only [distSq,z,Prod.fst,Prod.snd,mul_pow,hn₂]
    ring
  rw [H₂,add_mul,one_mul,hkn] at H₁
  have HH := (sq_le_sq₀ (show 0≤n+(1-R) by linarith) (by norm_num)).1 H₁
  linarith

theorem cap_ballHull_eq {R h : ℝ} (hh : 0≤h) (hhR : h≤R) (hR : R≤1) :
    ballHull (cap R h) = cap R h ∪ lowerCap R h := by
  ext v
  constructor
  · intro hv
    by_cases H : -h≤v.2
    · exact Or.inl ⟨ballHull_of_subset (hh.trans hhR) hR (fun w hw => hw.1) hv,H⟩
    · exact Or.inr ⟨(lt_of_not_ge H).le,hv _ (upper_cap_disk hh hhR hR)⟩
  · rintro (hc|hl)
    · exact fun _ h => h hc
    · exact lower_cap_inside hh hhR hR hl

#print axioms cap_ballHull_eq
end Alexander
