import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Topology

open Set
namespace SOJ

/-- If no segment enters the open positive quadrant, the entire set lies in one
half-plane with a nonnegative normal. -/
theorem slope {X : Type*} (S : Set X) (a b : X → ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t+u=1 →
      t*a x+u*a y ≤ 0 ∨ t*b x+u*b y ≤ 0) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 < c+d ∧ ∀ x ∈ S, c*a x+d*b x ≤ 0 := by
  classical
  by_cases ha : ∃ x ∈ S, 0 < a x
  · have hbax : ∀ x ∈ S, 0 < a x → b x ≤ 0 := by
      intro x hx hax
      rcases h x hx x hx 1 0 (by norm_num) (by norm_num) (by norm_num) with h'|h'
      · norm_num at h'
        linarith
      · simpa using h'
    let R : Set ℝ := {r | ∃ x ∈ S, 0 < a x ∧ r = -b x / a x}
    have hRne : R.Nonempty := by
      obtain ⟨x,hx,hax⟩ := ha
      exact ⟨_,x,hx,hax,rfl⟩
    have hRlb : ∀ r ∈ R, 0 ≤ r := by
      rintro r ⟨x,hx,hax,rfl⟩
      exact div_nonneg (neg_nonneg.mpr (hbax x hx hax)) hax.le
    have hRbdd : BddBelow R := ⟨0,hRlb⟩
    let c := sInf R
    have hc : 0 ≤ c := le_csInf hRne hRlb
    refine ⟨c,1,hc,by norm_num,by linarith,?_⟩
    intro y hy
    by_cases hay : 0 < a y
    · have hcy : c ≤ -b y / a y := csInf_le hRbdd ⟨y,hy,hay,rfl⟩
      have := (le_div_iff₀ hay).mp hcy
      linarith
    · by_cases hby : b y ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hay)]
      · have hbyp : 0 < b y := lt_of_not_ge hby
        have hnay : a y < 0 := by
          by_contra hn
          have ha0 : a y = 0 := le_antisymm (le_of_not_gt hay) (le_of_not_gt hn)
          obtain ⟨x,hx,hax⟩ := ha
          let e := b y / (2 * (b y + |b x|))
          have hden : 0 < 2*(b y+|b x|) := by positivity
          have he : 0 < e := by dsimp [e]; positivity
          have he2 : e < 1 := (div_lt_one hden).2 (by linarith [abs_nonneg (b x)])
          have he_eq : e* (2*(b y+|b x|))=b y := by dsimp [e]; field_simp
          have hbpos : 0 < e*b x+(1-e)*b y := by
            nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (b x)) he.le]
          rcases h x hx y hy e (1-e) he.le (by linarith) (by ring) with h'|h'
          · rw [ha0, mul_zero, add_zero] at h'
            exact (not_le_of_gt (mul_pos he hax)) h'
          · linarith
        have hratio : b y / (-a y) ≤ c := by
          apply le_csInf hRne
          rintro r ⟨x,hx,hax,rfl⟩
          apply (div_le_div_iff₀ (by linarith : 0 < -a y) hax).2
          by_contra hn
          have hcross : -b x * -a y < b y * a x := lt_of_not_ge hn
          -- There exists t such that both interpolated coordinates are positive.
          let A := (-a y)/(a x-a y)
          let B := b y/(b y-b x)
          have hda : 0 < a x-a y := by linarith
          have hdb : 0 < b y-b x := by linarith [hbax x hx hax]
          have hAB : A < B := by
            dsimp [A, B]
            apply (div_lt_div_iff₀ hda hdb).2
            nlinarith
          have hA0 : 0 ≤ A := by dsimp [A]; exact div_nonneg (by linarith) hda.le
          have hB1 : B ≤ 1 := by dsimp [B]; exact (div_le_one hdb).2 (by linarith [hbax x hx hax])
          let t := (A+B)/2
          have htA : A < t := by dsimp [t]; linarith
          have htB : t < B := by dsimp [t]; linarith
          have h1 : -a y < t*(a x-a y) := (div_lt_iff₀ hda).mp htA
          have h2 : t*(b y-b x)<b y := (lt_div_iff₀ hdb).mp htB
          rcases h x hx y hy t (1-t) (by linarith) (by linarith) (by ring) with hh|hh <;> nlinarith
        have := (div_le_iff₀ (show 0 < -a y by linarith)).mp hratio
        nlinarith
  · refine ⟨1,0,by norm_num,by norm_num,by norm_num,?_⟩
    intro x hx
    have : a x ≤ 0 := le_of_not_gt (fun hax => ha ⟨x,hx,hax⟩)
    simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pair visibility in the union of two closed convex sets implies visibility
of the full closed convex hull. Boundedness/compactness is not needed here. -/
theorem visibility {C D S : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hc : IsClosed C) (hd : IsClosed D)
    (h : ∀ x ∈ S, ∀ y ∈ S, segment ℝ x y ⊆ C ∪ D) :
    closure (convexHull ℝ S) ⊆ C ∪ D := by
  apply closure_minimal _ (hc.union hd)
  intro z hz
  by_contra hbad
  have hzC : z ∉ C := fun hzc => hbad (Or.inl hzc)
  have hzD : z ∉ D := fun hzd => hbad (Or.inr hzd)
  obtain ⟨f,α,hf,hfz⟩ := geometric_hahn_banach_closed_point hC hc hzC
  obtain ⟨g,β,hg,hgz⟩ := geometric_hahn_banach_closed_point hD hd hzD
  let a := fun x => f x - α
  let b := fun x => g x - β
  have hs : ∀ x ∈ S, ∀ y ∈ S, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t+u=1 →
      t*a x+u*a y ≤ 0 ∨ t*b x+u*b y ≤ 0 := by
    intro x hx y hy t u ht hu htu
    have hm : t • x + u • y ∈ C ∪ D := h x hx y hy ⟨t,u,ht,hu,htu,rfl⟩
    rcases hm with hm|hm
    · left
      have h' := (hf _ hm).le
      simp only [map_add, map_smul, smul_eq_mul] at h'
      dsimp [a]
      nlinarith [congrArg (fun v => v*α) htu]
    · right
      have h' := (hg _ hm).le
      simp only [map_add, map_smul, smul_eq_mul] at h'
      dsimp [b]
      nlinarith [congrArg (fun v => v*β) htu]
  obtain ⟨c,d,hc',hd',hcd,hS⟩ := slope S a b hs
  let J : Set E := {x | c*a x + d*b x ≤ 0}
  have hJ : Convex ℝ J := by
    intro x hx y hy t u ht hu htu
    change c*a x+d*b x ≤ 0 at hx
    change c*a y+d*b y ≤ 0 at hy
    change c*a (t • x + u • y)+d*b (t • x+u • y) ≤ 0
    have ha' : a (t • x + u • y)=t*a x+u*a y := by
      dsimp [a]; simp only [map_add,map_smul,smul_eq_mul]
      nlinarith [congrArg (fun v => v*α) htu]
    have hb' : b (t • x + u • y)=t*b x+u*b y := by
      dsimp [b]; simp only [map_add,map_smul,smul_eq_mul]
      nlinarith [congrArg (fun v => v*β) htu]
    rw [ha',hb']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hx, mul_nonpos_of_nonneg_of_nonpos hu hy]
  have hzJ := convexHull_min hS hJ hz
  change c*a z+d*b z ≤ 0 at hzJ
  have hza : 0 < a z := by dsimp [a]; linarith
  have hzb : 0 < b z := by dsimp [b]; linarith
  by_cases hcp : 0 < c
  · nlinarith [mul_pos hcp hza,mul_nonneg hd' hzb.le]
  · have hdp : 0 < d := by linarith
    nlinarith [mul_pos hdp hzb,mul_nonneg hc' hza.le]

end SOJ
