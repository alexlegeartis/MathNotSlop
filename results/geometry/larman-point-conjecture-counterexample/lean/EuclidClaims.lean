import Euclid
import BodyRev
import ConvexBody
import Geometry
open scoped InnerProductSpace
namespace Larman
noncomputable section
abbrev e := coordEquiv
def KE : Set E4 := e '' K

@[simp] lemma mem_KE (x : V) : e x ∈ KE ↔ x ∈ K := by
  constructor
  · rintro ⟨y,hy,H⟩
    exact e.injective H ▸ hy
  · exact fun h => ⟨x,h,rfl⟩
lemma interior_image : e '' interior K = interior KE :=
  e.toHomeomorph.image_interior K
@[simp] lemma int_KE (x : V) : e x ∈ interior KE ↔ x ∈ interior K := by
  rw [← interior_image]
  constructor
  · rintro ⟨y,hy,H⟩
    exact e.injective H ▸ hy
  · exact fun h => ⟨x,h,rfl⟩
lemma e_ne_zero {x : V} (h : x ≠ 0) : e x ≠ 0 := by
  intro H
  apply h
  exact e.injective (H.trans e.map_zero.symm)
lemma symm_ne_zero {x : E4} (h : x ≠ 0) : e.symm x ≠ 0 := by
  intro H
  apply h
  exact e.symm.injective (H.trans e.symm.map_zero.symm)

def ConvexBodyE (S : Set E4) : Prop := IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty
lemma KE_strictConvex : StrictConvex ℝ KE := by
  exact K_strictConvex.linear_image e.toLinearEquiv.toLinearMap e.toHomeomorph.isOpenMap
lemma KE_convexBody : ConvexBodyE KE := by
  exact ⟨K_compact.image e.continuous,KE_strictConvex.convex,⟨e p,(int_KE p).mpr p_int⟩⟩
lemma KE_central (x : E4) : x ∈ KE ↔ -x ∈ KE := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← e.map_neg,mem_KE,mem_KE]
  exact K_central y

def reflE (n : E4) (k : ℝ) (x : E4) : E4 := x-(2*(⟪x,n⟫_ℝ-k)) • n
def MirrorE (S : Set E4) (u : E4) (c : ℝ) (n : E4) (k : ℝ) : Prop :=
  ⟪n,n⟫_ℝ=1 ∧ ⟪n,u⟫_ℝ=0 ∧ ∀ x, ⟪x,u⟫_ℝ=c → (x∈S ↔ reflE n k x∈S)
def LarmanE (S : Set E4) (x : E4) : Prop :=
  x∈interior S ∧ ∀ u : E4, u ≠ 0 → ∃ n k, MirrorE S u ⟪x,u⟫_ℝ n k
def RevolutionE (S : Set E4) (x : E4) : Prop :=
  x∈interior S ∧ ∀ u : E4, u ≠ 0 → ∃ n, MirrorE S u ⟪x,u⟫_ℝ n ⟪x,n⟫_ℝ
lemma refl_transfer (n x : V) (k : ℝ) : e (refl n k x)=reflE (e n) k (e x) := by
  unfold reflE refl
  rw [map_sub,map_smul,coord_inner]
lemma mirror_transfer (u n : V) (c k : ℝ) : Mirror K u c n k ↔ MirrorE KE (e u) c (e n) k := by
  constructor
  · intro ⟨h1,h2,H⟩
    refine ⟨by rwa [coord_inner],by rwa [coord_inner],?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [coord_inner] at hx
    rw [← refl_transfer,mem_KE,mem_KE]
    exact H y hx
  · intro ⟨h1,h2,H⟩
    refine ⟨by simpa only [coord_inner] using h1,by simpa only [coord_inner] using h2,?_⟩
    intro x hx
    have H' := H (e x) (by rwa [coord_inner])
    rw [← refl_transfer,mem_KE,mem_KE] at H'
    exact H'
lemma larman_forward {x : V} (h : LarmanPoint K x) : LarmanE KE (e x) := by
  refine ⟨(int_KE x).mpr h.1,?_⟩
  intro u hu
  obtain ⟨v,rfl⟩ := e.surjective u
  have hv : v ≠ 0 := by intro H; apply hu; rw [H,map_zero]
  obtain ⟨n,k,hn⟩ := h.2 v hv
  refine ⟨e n,k,?_⟩
  rw [coord_inner]
  exact (mirror_transfer _ _ _ _).mp hn
lemma revolution_forward {x : V} (h : RevolutionPoint K x) : RevolutionE KE (e x) := by
  refine ⟨(int_KE x).mpr h.1,?_⟩
  intro u hu
  obtain ⟨v,rfl⟩ := e.surjective u
  have hv : v ≠ 0 := by intro H; apply hu; rw [H,map_zero]
  obtain ⟨n,hn⟩ := h.2 v hv
  refine ⟨e n,?_⟩
  rw [coord_inner,coord_inner]
  exact (mirror_transfer _ _ _ _).mp hn
lemma revolution_backward {x : V} (h : RevolutionE KE (e x)) : RevolutionPoint K x := by
  refine ⟨(int_KE x).mp h.1,?_⟩
  intro u hu
  obtain ⟨m,hm⟩ := h.2 (e u) (e_ne_zero hu)
  obtain ⟨n,rfl⟩ := e.surjective m
  rw [coord_inner,coord_inner] at hm
  exact ⟨n,(mirror_transfer _ _ _ _).mpr hm⟩
theorem all_larman_E (x : E4) (hx : x∈interior KE) : LarmanE KE x := by
  obtain ⟨y,rfl⟩ := e.surjective x
  exact larman_forward (every_larman ((int_KE y).mp hx))
theorem two_mirrors_E (u : E4) (c : ℝ) :
    ∃ n m : E4, MirrorE KE u c n 0 ∧ MirrorE KE u c m 0 ∧ ⟪n,m⟫_ℝ=0 := by
  obtain ⟨v,rfl⟩ := e.surjective u
  obtain ⟨n,m,hn,hm,H⟩ := two_mirrors v c
  exact ⟨e n,e m,(mirror_transfer _ _ _ _).mp hn,(mirror_transfer _ _ _ _).mp hm,by rwa [coord_inner]⟩

def radialE (q u x : E4) : E4 := x-(q+(⟪x-q,u⟫_ℝ) • u)
def BodyRevE (S : Set E4) : Prop :=
  ∃ q u : E4, ⟪u,u⟫_ℝ=1 ∧ ∀ x y : E4,
    ⟪x-q,u⟫_ℝ=⟪y-q,u⟫_ℝ →
    ⟪radialE q u x,radialE q u x⟫_ℝ=⟪radialE q u y,radialE q u y⟫_ℝ →
    (x∈S ↔ y∈S)
def EllipsoidE (S : Set E4) : Prop :=
  ∃ c : E4, ∃ Q : E4 → ℝ, Continuous Q ∧
    (∀ r : ℝ, ∀ x, Q (r • x)=r^2 * Q x) ∧
    (∀ x y, Q (x+y)+Q (x-y)=2*Q x+2*Q y) ∧
    (∀ x, x∈S ↔ Q (x-c)≤1)
lemma radial_transfer (q u x : V) : e (radial q u x)=radialE (e q) (e u) (e x) := by
  unfold radial radialE
  rw [map_sub,map_add,map_smul,← map_sub,coord_inner]
theorem KE_not_BodyRev : ¬ BodyRevE KE := by
  rintro ⟨Q,U,hu,H⟩
  obtain ⟨q,rfl⟩ := e.surjective Q
  obtain ⟨u,rfl⟩ := e.surjective U
  rw [coord_inner] at hu
  apply not_BodyRev
  refine ⟨q,u,hu,?_⟩
  intro x y h1 h2
  have h := H (e x) (e y) ?_ ?_
  · simpa only [mem_KE] using h
  · rw [← map_sub,← map_sub,coord_inner,coord_inner,h1]
  · rw [← radial_transfer,← radial_transfer,coord_inner,coord_inner,h2]
theorem KE_not_Ellipsoid : ¬ EllipsoidE KE := by
  rintro ⟨c,Q,hc,hom,par,h⟩
  obtain ⟨u,rfl⟩ := e.surjective c
  apply not_Ellipsoid
  refine ⟨u,Q∘e,hc.comp e.continuous,?_,?_,?_⟩
  · intro r x
    change Q (e (r • x))=r^2*Q (e x)
    rw [map_smul,hom]
  · intro x y
    change Q (e (x+y))+Q (e (x-y))=2*Q (e x)+2*Q (e y)
    rw [map_add,map_sub,par]
  · intro x
    change x∈K ↔ Q (e (x-u))≤1
    rw [map_sub,← h,mem_KE]

theorem conjecture2_false_E4 :
    ¬ (∀ S : Set E4, ConvexBodyE S → ∀ x : E4, LarmanE S x → ¬ RevolutionE S x →
        EllipsoidE S ∨ BodyRevE S) := by
  intro H
  have hn : ¬ RevolutionE KE (e p) := fun h => p_not_revolution (revolution_backward h)
  rcases H KE KE_convexBody (e p) (larman_forward (every_larman p_int)) hn with h|h
  · exact KE_not_Ellipsoid h
  · exact KE_not_BodyRev h
theorem theorem1_false_E4 :
    ¬ (∀ S : Set E4, ConvexBodyE S → StrictConvex ℝ S →
        (∀ x : E4, x∈S ↔ -x∈S) → ∀ x : E4, x ≠ 0 → RevolutionE S x → BodyRevE S) := by
  intro H
  exact KE_not_BodyRev (H KE KE_convexBody KE_strictConvex KE_central (e q)
    (e_ne_zero q_noncentral) (revolution_forward q_revolution))
end
end Larman
