import CapGeometry
import ArcEnvelope
open Set
namespace Alexander

def normalize (q : Plane) (a b : ℝ) (x : Plane) : Plane :=
  (b*(x.1-q.1)-a*(x.2-q.2), a*(x.1-q.1)+b*(x.2-q.2))

theorem normalize_distSq (q : Plane) {a b : ℝ} (hab : a^2+b^2=1) (x y : Plane) :
    distSq (normalize q a b x) (normalize q a b y) = distSq x y := by
  simp only [normalize,distSq]
  linear_combination ((x.1-y.1)^2+(x.2-y.2)^2)*hab

theorem normalize_surj (q : Plane) {a b : ℝ} (hab : a^2+b^2=1) :
    Function.Surjective (normalize q a b) := by
  intro z
  refine ⟨(q.1+b*z.1+a*z.2,q.2-a*z.1+b*z.2),?_⟩
  apply Prod.ext
  · simp only [normalize]
    linear_combination z.1*hab
  · simp only [normalize]
    linear_combination z.2*hab

theorem normalize_apply_self (q : Plane) (a b : ℝ) : normalize q a b q = (0,0) := by
  simp [normalize]

theorem ballHull_mono {S T : Set Plane} (h : S ⊆ T) : ballHull S ⊆ ballHull T :=
  fun _ hx w hw => hx w (h.trans hw)

theorem subset_ballHull (S : Set Plane) : S ⊆ ballHull S :=
  fun _ hv _ hh => hh hv

theorem ballHull_idem (S : Set Plane) : ballHull (ballHull S) = ballHull S := by
  apply Subset.antisymm
  · intro x hx w hw
    exact hx w (fun _ hz => hz w hw)
  · exact subset_ballHull _

theorem disk_normalize_image (q : Plane) {a b : ℝ} (hab : a^2+b^2=1) (x : Plane) (r : ℝ) :
    normalize q a b '' disk x r = disk (normalize q a b x) r := by
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (normalize_distSq q hab y x).trans_le hy
  · intro hv
    obtain ⟨y,rfl⟩ := normalize_surj q hab v
    refine ⟨y,?_,rfl⟩
    exact (normalize_distSq q hab y x).symm.trans_le hv

theorem ballHull_normalize_image (q : Plane) {a b : ℝ} (hab : a^2+b^2=1) (S : Set Plane) :
    normalize q a b '' ballHull S = ballHull (normalize q a b '' S) := by
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩ w hw
    obtain ⟨z,rfl⟩ := normalize_surj q hab w
    have H : S ⊆ disk z 1 := by
      intro u hu
      exact (normalize_distSq q hab u z).symm.trans_le (hw ⟨u,hu,rfl⟩)
    exact (normalize_distSq q hab y z).trans_le (hy z H)
  · intro hv
    obtain ⟨y,rfl⟩ := normalize_surj q hab v
    refine ⟨y,?_,rfl⟩
    intro w hw
    have h : normalize q a b '' S ⊆ disk (normalize q a b w) 1 := by
      rw [← disk_normalize_image q hab w 1]
      exact image_mono hw
    exact (normalize_distSq q hab y w).symm.trans_le (hv _ h)

theorem support_to_cap {R h a b : ℝ} (hab : a^2+b^2=1) (q e : Plane) (S : Set Plane)
    (hS : S ⊆ disk q R) (he : e ∈ disk q h) (hh : 0≤h)
    (hs : ∀ x∈S, a*(e.1-q.1)+b*(e.2-q.2)≤a*(x.1-q.1)+b*(x.2-q.2)) :
    normalize q a b '' S ⊆ cap R h := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := hx
  constructor
  · change distSq (normalize q a b v) (0,0) ≤ R^2
    rw [← normalize_apply_self q a b,normalize_distSq q hab]
    exact hS hv
  · have H : |a*(e.1-q.1)+b*(e.2-q.2)|≤h := by
      apply (sq_le_sq₀ (abs_nonneg _) hh).1
      rw [sq_abs]
      change distSq e q ≤ h^2 at he
      simp only [distSq] at he
      have eq : (a*(e.1-q.1)+b*(e.2-q.2))^2 + (b*(e.1-q.1)-a*(e.2-q.2))^2 =
          (e.1-q.1)^2+(e.2-q.2)^2 := by
        linear_combination ((e.1-q.1)^2+(e.2-q.2)^2)*hab
      nlinarith only [eq,he,sq_nonneg (b*(e.1-q.1)-a*(e.2-q.2))]
    change -h≤a*(v.1-q.1)+b*(v.2-q.2)
    exact (abs_le.mp H).1.trans (hs _ hv)

theorem support_hull_to_cap {R h a b : ℝ} (hab : a^2+b^2=1) (q e : Plane) (S : Set Plane)
    (hS : S ⊆ disk q R) (he : e ∈ disk q h) (hh : 0≤h)
    (hs : ∀ x∈S, a*(e.1-q.1)+b*(e.2-q.2)≤a*(x.1-q.1)+b*(x.2-q.2)) :
    normalize q a b '' ballHull S ⊆ ballHull (cap R h) := by
  rw [ballHull_normalize_image q hab S]
  exact ballHull_mono (support_to_cap hab q e S hS he hh hs)

theorem opposite_force_center {S : Set Plane} (he : ((1:ℝ), (0:ℝ)) ∈ S)
    (hw : ((-1:ℝ), (0:ℝ)) ∈ S) (z : Plane) (hz : S ⊆ disk z 1) :
    z = (0,0) := by
  have H := hz he
  have K := hz hw
  change distSq (1,0) z ≤ 1^2 at H
  change distSq (-1,0) z ≤ 1^2 at K
  simp only [distSq] at H K
  apply Prod.ext
  · have J : z.1^2≤0 := by nlinarith only [H,K,sq_nonneg z.2]
    exact ((sq_nonpos_iff z.1).1 J)
  · have J : z.2^2≤0 := by nlinarith only [H,K,sq_nonneg z.1]
    exact ((sq_nonpos_iff z.2).1 J)

theorem ballHull_of_opposite {S : Set Plane} (hS : S ⊆ disk (0,0) 1)
    (he : ((1:ℝ), (0:ℝ)) ∈ S) (hw : ((-1:ℝ), (0:ℝ)) ∈ S) :
    ballHull S = disk (0,0) 1 := by
  apply Subset.antisymm
  · exact fun _ hx => hx _ hS
  · intro x hx z hz
    rw [opposite_force_center he hw z hz]
    exact hx

def BoundedPerimeterMono (per : Set Plane → ℝ) : Prop :=
  ∀ (A B : Set Plane) (q : Plane) (r : ℝ), B⊆disk q r → A⊆B → per A≤per B

theorem radius_one_perimeter {S T : Set Plane} (hS : S ⊆ disk (0,0) 1)
    (hT : T ⊆ disk (0,0) 1) (he : ((1:ℝ), (0:ℝ)) ∈ S)
    (hw : ((-1:ℝ), (0:ℝ)) ∈ S) (per : Set Plane → ℝ)
    (mono : BoundedPerimeterMono per) :
    per (ballHull T) ≤ per (ballHull S) := by
  rw [ballHull_of_opposite hS he hw]
  exact mono _ _ _ _ Subset.rfl (fun _ hx => hx _ hT)

#print axioms support_hull_to_cap
#print axioms radius_one_perimeter
end Alexander
