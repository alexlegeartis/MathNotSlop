import Corners
namespace CubeFacet
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev H3 := Fin 4 → ℝ
abbrev H4 := Fin 5 → ℝ

def StdCube : Set V3 := {u | ∀ j, -1≤u j ∧ u j≤1}
def stdCorner (u : Bits) : V3 := fun i => if u i then 1 else -1
def hom3 (u : V3) : H3 := Fin.cons 1 u
def hom4 (p : V) : H4 := Fin.cons 1 p
def tail4 (z : H4) : V := fun i => z i.succ

@[simp] lemma hom3_0 (u : V3) : hom3 u 0=1 := rfl
@[simp] lemma hom3_succ (u : V3) (i : Fin 3) : hom3 u i.succ=u i := rfl
@[simp] lemma hom4_0 (u : V) : hom4 u 0=1 := rfl
@[simp] lemma hom4_succ (u : V) (i : Fin 4) : hom4 u i.succ=u i := rfl

lemma stdCorner_mem (u : Bits) : stdCorner u∈StdCube := by
  intro i
  cases h:u i <;> norm_num [stdCorner,h]

lemma stdCorner_inj : Function.Injective stdCorner := by
  intro u v h
  funext i
  have he := congrFun h i
  cases hu:u i <;> cases hv:v i
  all_goals try norm_num [stdCorner,hu,hv] at he
  all_goals norm_num [hu,hv]

lemma cube_convex (u v : V3) (hu : u∈StdCube) (hv : v∈StdCube)
    (s : ℝ) (hs : 0≤s) (ht : s≤1) : s • u+(1-s) • v∈StdCube := by
  intro j
  obtain ⟨hu₁,hu₂⟩ := hu j
  obtain ⟨hv₁,hv₂⟩ := hv j
  have ht' : 0≤1-s := by linarith
  constructor <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · nlinarith only [mul_le_mul_of_nonneg_left hu₁ hs,mul_le_mul_of_nonneg_left hv₁ ht']
  · nlinarith only [mul_le_mul_of_nonneg_left hu₂ hs,mul_le_mul_of_nonneg_left hv₂ ht']

lemma hom3_combo (u v : V3) (s : ℝ) :
    hom3 (s • u+(1-s) • v)=s • hom3 u+(1-s) • hom3 v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

def firstCoord (L : H3 →ₗ[ℝ] H4) (u : V3) : ℝ := L (hom3 u) 0

lemma first_combo (L : H3 →ₗ[ℝ] H4) (u v : V3) (s : ℝ) :
    firstCoord L (s • u+(1-s) • v) =
      s*firstCoord L u+(1-s)*firstCoord L v := by
  simp [firstCoord,hom3_combo]

-- Ordinary projective equivalence of the entire standard cube with F,
-- as an injective homogeneous linear map, with nonzero affine denominators.
structure Projectivity (F : Set V) where
  L : H3 →ₗ[ℝ] H4
  inj : Function.Injective L
  image : ∀ u∈StdCube, ∃ p∈F, ∃ c : ℝ, c≠0 ∧ L (hom3 u)=c • hom4 p
  onto : ∀ p∈F, ∃ u∈StdCube, ∃ c : ℝ, c≠0 ∧ L (hom3 u)=c • hom4 p

def ProjectiveCube (F : Set V) : Prop := Nonempty (Projectivity F)

structure PosProjectivity (F : Set V) where
  L : H3 →ₗ[ℝ] H4
  inj : Function.Injective L
  image : ∀ u∈StdCube, ∃ p∈F, ∃ c : ℝ, 0<c ∧ L (hom3 u)=c • hom4 p
  onto : ∀ p∈F, ∃ u∈StdCube, ∃ c : ℝ, 0<c ∧ L (hom3 u)=c • hom4 p

lemma first_eq {L : H3→ₗ[ℝ] H4} {u : V3} {p : V} {c : ℝ}
    (h : L (hom3 u)=c • hom4 p) : firstCoord L u=c := by
  have := congrFun h 0
  simpa [firstCoord] using this

lemma first_ne {F : Set V} (Q : Projectivity F) {u : V3} (hu : u∈StdCube) :
    firstCoord Q.L u≠0 := by
  obtain ⟨p,hp,c,hc,h⟩ := Q.image u hu
  rw [first_eq h]
  exact hc

lemma sign_no_cross {F : Set V} (Q : Projectivity F) {u v : V3}
    (hu : u∈StdCube) (hv : v∈StdCube)
    (hpos : 0<firstCoord Q.L u) (hneg : firstCoord Q.L v<0) : False := by
  let a := firstCoord Q.L u
  let b := firstCoord Q.L v
  let t := (-b)/(a-b)
  have hden : 0<a-b := by dsimp [a,b]; linarith
  have ht : 0<t := div_pos (by dsimp [b]; linarith) hden
  have ht1 : t<1 := (div_lt_one hden).2 (by dsimp [a,b]; linarith)
  have hmem := cube_convex u v hu hv t ht.le ht1.le
  apply first_ne Q hmem
  rw [first_combo]
  change t*a+(1-t)*b=0
  dsimp [t]
  field_simp [hden.ne']
  ring

lemma pos_same {F : Set V} (Q : Projectivity F) {u v : V3}
    (hu : u∈StdCube) (hv : v∈StdCube) (h : 0<firstCoord Q.L u) :
    0<firstCoord Q.L v := by
  rcases lt_or_gt_of_ne (first_ne Q hv) with hneg|hpos
  · exact False.elim (sign_no_cross Q hu hv h hneg)
  · exact hpos

lemma neg_same {F : Set V} (Q : Projectivity F) {u v : V3}
    (hu : u∈StdCube) (hv : v∈StdCube) (h : firstCoord Q.L u<0) :
    firstCoord Q.L v<0 := by
  rcases lt_or_gt_of_ne (first_ne Q hv) with hneg|hpos
  · exact hneg
  · exact False.elim (sign_no_cross Q hv hu hpos h)

lemma orient {F : Set V} (Q : Projectivity F) : Nonempty (PosProjectivity F) := by
  let u₀ : V3 := 0
  have h0 : u₀∈StdCube := by intro j; change -1≤(0:ℝ) ∧ 0≤1; norm_num
  rcases lt_or_gt_of_ne (first_ne Q h0) with hneg|hpos
  · refine ⟨⟨-Q.L,?_,?_,?_⟩⟩
    · intro u v huv
      apply Q.inj
      simpa using huv
    · intro u hu
      obtain ⟨p,hp,c,hc,he⟩ := Q.image u hu
      have hh := neg_same Q h0 hu hneg
      rw [first_eq he] at hh
      refine ⟨p,hp,-c,by linarith,?_⟩
      simp [he]
    · intro p hp
      obtain ⟨u,hu,c,hc,he⟩ := Q.onto p hp
      have hh := neg_same Q h0 hu hneg
      rw [first_eq he] at hh
      refine ⟨u,hu,-c,by linarith,?_⟩
      simp [he]
  · refine ⟨⟨Q.L,Q.inj,?_,?_⟩⟩
    · intro u hu
      obtain ⟨p,hp,c,hc,he⟩ := Q.image u hu
      have hh := pos_same Q h0 hu hpos
      rw [first_eq he] at hh
      exact ⟨p,hp,c,hh,he⟩
    · intro p hp
      obtain ⟨u,hu,c,hc,he⟩ := Q.onto p hp
      have hh := pos_same Q h0 hu hpos
      rw [first_eq he] at hh
      exact ⟨u,hu,c,hh,he⟩

lemma proj_same_input {L : H3→ₗ[ℝ] H4} {u : V3} {p q : V} {c d : ℝ}
    (hc : c≠0) (hp : L (hom3 u)=c • hom4 p) (hq : L (hom3 u)=d • hom4 q) :
    p=q := by
  have he : c=d := (first_eq hp).symm.trans (first_eq hq)
  subst d
  have h := hp.symm.trans hq
  funext i
  have hi := congrFun h i.succ
  simp only [Pi.smul_apply, hom4_succ, smul_eq_mul] at hi
  exact mul_left_cancel₀ hc hi

lemma proj_same_output {L : H3→ₗ[ℝ] H4} (hi : Function.Injective L)
    {u v : V3} {p : V} {c d : ℝ} (hc : c≠0) (hd : d≠0)
    (hu : L (hom3 u)=c • hom4 p) (hv : L (hom3 v)=d • hom4 p) :
    u=v := by
  have h : d • hom3 u=c • hom3 v := hi (by simp [hu,hv,smul_smul,mul_comm])
  have he := congrFun h 0
  simp at he
  subst d
  funext j
  have hh := congrFun h j.succ
  simp only [Pi.smul_apply, hom3_succ, smul_eq_mul] at hh
  exact mul_left_cancel₀ hc hh

end
end CubeFacet
