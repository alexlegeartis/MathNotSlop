import VertexPull
import Fixed
namespace CubeFacet
noncomputable section

def axis (j : Fin 3) : H3 := Fin.cons 0 (Pi.single j (1:ℝ))
lemma axis_ne (j : Fin 3) : axis j≠0 := by
  intro h
  have H := congrFun h j.succ
  simp [axis] at H

lemma hom3_decomp (u : V3) : hom3 u=hom3 0+∑ j, u j • axis j := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [axis,Finset.sum_apply]
  · simp [axis,Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']

def Slack (A : Fin 7→V) (b : Fin 7→ℝ) (i : Fin 7) : H4→ₗ[ℝ] ℝ where
  toFun := fun h => b i*h 0-Eval (A i) (tail4 h)
  map_add' := by
    intro x y
    change b i*(x 0+y 0)-Eval (A i) (tail4 x+tail4 y)=_
    rw [eval_add]
    ring
  map_smul' := by
    intro c x
    change b i*(c*x 0)-Eval (A i) (c • tail4 x)=c*(b i*x 0-Eval (A i) (tail4 x))
    rw [eval_smul]
    ring

@[simp] lemma slack_hom (A : Fin 7→V) (b : Fin 7→ℝ) (i : Fin 7) (p : V) :
    Slack A b i (hom4 p)=b i-Eval (A i) p := by change b i*1-Eval (A i) p=_; rw [mul_one]

def Pull {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0)) (i : Fin 7) :
    H3→ₗ[ℝ] ℝ := (Slack A b i).comp Q.L

def off {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0)) (i : Fin 7) :=
  Pull Q i (hom3 0)
def coeff {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0)) (i : Fin 7) (j : Fin 3) :=
  Pull Q i (axis j)

lemma pull_affine {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0)) (i : Fin 7) (u : V3) :
    Pull Q i (hom3 u)=off Q i+∑ j, coeff Q i j*u j := by
  rw [hom3_decomp,map_add,map_sum]
  simp [off,coeff,mul_comm]

lemma pull_val {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0)) (i : Fin 7) (u : Bits) :
    Pull Q i (hom3 (stdCorner u))=CubeFix.val (off Q i) (coeff Q i) u := by
  rw [pull_affine]
  rfl

lemma pull_nonneg {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0))
    (i : Fin 7) (u : V3) (hu : u∈StdCube) : 0≤Pull Q i (hom3 u) := by
  obtain ⟨p,hp,c,hc,he⟩ := Q.image u hu
  change 0≤Slack A b i (Q.L (hom3 u))
  rw [he,map_smul,slack_hom]
  exact mul_nonneg hc.le (sub_nonneg.mpr (hp.1 i))

lemma pull_F_zero {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0))
    (u : V3) (hu : u∈StdCube) : Pull Q 0 (hom3 u)=0 := by
  obtain ⟨p,hp,c,hc,he⟩ := Q.image u hu
  change Slack A b 0 (Q.L (hom3 u))=0
  rw [he,map_smul,slack_hom,hp.2,sub_self,smul_zero]

lemma pull_F_axis {A : Fin 7→V} {b : Fin 7→ℝ} (Q : PosProjectivity (FaceAt A b 0))
    (j : Fin 3) : Pull Q 0 (axis j)=0 := by
  let u : V3 := Pi.single j 1
  have hu : u∈StdCube := by
    intro i
    by_cases h : i=j <;> simp [u,Pi.single_apply,h] <;> norm_num
  have h0 : (0:V3)∈StdCube := by intro i; change -1≤(0:ℝ) ∧ 0≤1; norm_num
  have he : hom3 u=hom3 0+axis j := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [hom3,axis,u]
  have h := pull_F_zero Q u hu
  rw [he,map_add,pull_F_zero Q 0 h0,zero_add] at h
  exact h

structure PreData {A : Fin 7→V} {b : Fin 7→ℝ} (M : MarkedData A b)
    (Q : PosProjectivity (FaceAt A b 0)) where
  f : Bits→Bits
  inj : Function.Injective f
  surj : Function.Surjective f
  lam : Bits→ℝ
  pos : ∀ u, 0<lam u
  eq : ∀ u, Q.L (hom3 (stdCorner (f u)))=lam u • hom4 (M.c u)

lemma get_pre {A : Fin 7→V} {b : Fin 7→ℝ} (M : MarkedData A b)
    (Q : PosProjectivity (FaceAt A b 0)) : Nonempty (PreData M Q) := by
  classical
  choose v hv a ha he using fun u : Bits => Q.onto (M.c u) (marked_face_mem M u)
  choose f hf using fun u : Bits => vertex_preimage Q (M.c_vertex u) (hv u) (ha u) (he u)
  have he' (u : Bits) := he u
  have hmap (u : Bits) : Q.L (hom3 (stdCorner (f u)))=a u • hom4 (M.c u) := by
    rw [hf]
    exact he u
  have inj : Function.Injective f := by
    intro u v huv
    have hu := hmap u
    rw [huv] at hu
    exact M.c_inj (proj_same_input (ha u).ne' hu (hmap v))
  exact ⟨⟨f,inj,Finite.surjective_of_injective inj,a,ha,hmap⟩⟩

lemma zero_mask {A : Fin 7→V} {b : Fin 7→ℝ} {M : MarkedData A b}
    {Q : PosProjectivity (FaceAt A b 0)} (R : PreData M Q) (i : Fin 7) (u : Bits) :
    CubeFix.val (off Q i) (coeff Q i) (R.f u)=0 ↔ Mask u i := by
  rw [← pull_val]
  change Slack A b i (Q.L (hom3 (stdCorner (R.f u))))=0 ↔ _
  rw [R.eq,map_smul,slack_hom]
  change R.lam u * (b i-Eval (A i) (M.c u))=0 ↔ _
  rw [mul_eq_zero,or_iff_right (R.pos u).ne',sub_eq_zero]
  exact eq_comm.trans (mem_active.symm.trans (M.c_active u i))

-- Each of the four distinguished sides contains exactly four cube corners.
instance maskDecidable (u : Bits) (i : Fin 7) : Decidable (Mask u i) := by unfold Mask; infer_instance

def SideIndex (i : Fin 7) : Prop := i=1 ∨ i=2 ∨ i=3 ∨ i=4

instance sideDecidable (i : Fin 7) : Decidable (SideIndex i) := by unfold SideIndex; infer_instance

def maskSet (i : Fin 7) : Finset Bits := Finset.univ.filter fun u => Mask u i

lemma mask_card {i : Fin 7} (hi : SideIndex i) : (maskSet i).card=4 := by
  rcases hi with rfl|rfl|rfl|rfl <;> decide

lemma has_mask {i : Fin 7} (hi : SideIndex i) : ∃ a b : Bits, Mask a i ∧ ¬Mask b i := by
  rcases hi with rfl|rfl|rfl|rfl <;> decide

lemma val_single (r : ℝ) (d : Fin 3→ℝ) (j : Fin 3)
    (h : ∀ k, k≠j → d k=0) (v : Bits) :
    CubeFix.val r d v=r+d j*CubeFix.corner v j := by
  unfold CubeFix.val
  congr 1
  rw [Finset.sum_eq_single j]
  · intro k hk hkj
    rw [h k hkj,zero_mul]
  · simp

lemma support_one {A : Fin 7→V} {b : Fin 7→ℝ} {M : MarkedData A b}
    {Q : PosProjectivity (FaceAt A b 0)} (R : PreData M Q) (i : Fin 7)
    (hi : SideIndex i) :
    ∃ j : Fin 3, ∃ t : Bool,
      (∀ k, k≠j → coeff Q i k=0) ∧ (∀ u, Mask u i ↔ R.f u j=t) := by
  classical
  have pos (v : Bits) : 0≤CubeFix.val (off Q i) (coeff Q i) v := by
    rw [← pull_val]
    exact pull_nonneg Q i _ (stdCorner_mem v)
  let S := (maskSet i).image R.f
  have hcard : S.card=4 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ R.inj,mask_card hi]
  have hz (v : Bits) (hv : v∈S) : CubeFix.val (off Q i) (coeff Q i) v=0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (zero_mask R i u).mpr ((Finset.mem_filter.mp hu).2)
  have hone (j k : Fin 3) (hj : coeff Q i j≠0) (hk : coeff Q i k≠0) : j=k := by
    by_contra hn
    have hs := CubeFix.small S hn (fun x hx y hy => ⟨
      CubeFix.fixed pos (hz x hx) (hz y hy) j hj,
      CubeFix.fixed pos (hz x hx) (hz y hy) k hk⟩)
    omega
  obtain ⟨a,v,ha,hv⟩ := has_mask hi
  have hza := (zero_mask R i a).mpr ha
  have hzne : ∃ j : Fin 3, coeff Q i j≠0 := by
    by_contra! h
    have he (v : Bits) : CubeFix.val (off Q i) (coeff Q i) v=off Q i := by simp [CubeFix.val,h]
    have h0 := (he (R.f a)).symm.trans hza
    apply hv
    exact (zero_mask R i _).mp ((he (R.f v)).trans h0)
  obtain ⟨j,hj⟩ := hzne
  have hother (k : Fin 3) (hk : k≠j) : coeff Q i k=0 := by
    by_contra hh
    exact hk (hone k j hh hj)
  refine ⟨j,R.f a j,hother,?_⟩
  intro u
  constructor
  · intro hu
    exact CubeFix.fixed pos ((zero_mask R i u).mpr hu) hza j hj
  · intro hu
    apply (zero_mask R i u).mp
    rw [val_single _ _ _ hother] at hza ⊢
    simpa [CubeFix.corner,hu] using hza

end
end CubeFacet
