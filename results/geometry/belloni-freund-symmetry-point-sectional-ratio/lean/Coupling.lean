import Anchor
import Pyramid
open Set Function MeasureTheory Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

def xpart (m d : ℕ) : Space m d→ₗ[ℝ]X m :=
  (LinearMap.fst ℝ (X m) (X d)).comp (LinearMap.fst ℝ (H m d) ℝ)

def zpart (m d : ℕ) : Space m d→ₗ[ℝ]Z d :=
  ((LinearMap.snd ℝ (X m) (X d)).comp (LinearMap.fst ℝ (H m d) ℝ)).prod (LinearMap.snd ℝ (H m d) ℝ)

@[simp] theorem xpart_apply (m d : ℕ) (p : Space m d) : xpart m d p=p.1.1 := rfl
@[simp] theorem zpart_apply (m d : ℕ) (p : Space m d) : zpart m d p=(p.1.2,p.2) := rfl

def productAB (α : ℝ) (m d : ℕ) : Set (Space m d) :=
  {p | xpart m d p∈A α m ∧ zpart m d p∈B α d}

def K (α ε : ℝ) (m d : ℕ) : Set (Space m d) :=
  {p | gA α m (xpart m d p)+ε*gB α d (zpart m d p)≤1 ∧
    ε*gA α m (xpart m d p)+gB α d (zpart m d p)≤1}

def scaleC (ε : ℝ) : ℝ := (1+ε)⁻¹

theorem scaleC_pos {ε : ℝ} (hε : 0<ε) : 0<scaleC ε := by unfold scaleC; positivity
theorem scaleC_mul {ε : ℝ} (hε : 0<ε) : scaleC ε*(1+ε)=1 :=
  inv_mul_cancel₀ (by linarith)

theorem K_subset_product {α ε : ℝ} (hε : 0≤ε) (m d : ℕ) : K α ε m d⊆productAB α m d := by
  intro p hp
  change gA α m (xpart m d p)+ε*gB α d (zpart m d p)≤1 ∧
    ε*gA α m (xpart m d p)+gB α d (zpart m d p)≤1 at hp
  change gA α m (xpart m d p)≤1 ∧ gB α d (zpart m d p)≤1
  exact ⟨by linarith [hp.1,mul_nonneg hε (gB_nonneg α d (zpart m d p))],
    by linarith [hp.2,mul_nonneg hε (gA_nonneg α m (xpart m d p))]⟩

theorem product_compact {α : ℝ} (hα : 0<α) (hα1 : α≤1) (m d : ℕ) :
    IsCompact (productAB α m d) := by
  let f : X m × Z d→Space m d := fun p=>((p.1,p.2.1),p.2.2)
  have he : productAB α m d=f '' (A α m ×ˢ B α d) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p.1.1,(p.1.2,p.2)),hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  rw [he]
  exact ((A_body hα m).1.prod (B_body hα hα1 d).1).image (by unfold f; fun_prop)

theorem scaled_product_subset {α ε : ℝ} (hε : 0<ε) (m d : ℕ) :
    scaleC ε • productAB α m d⊆K α ε m d := by
  rintro p ⟨q,hq,rfl⟩
  have hc := scaleC_pos hε
  have he := scaleC_mul hε
  have h1 : gA α m (xpart m d q)≤1 := hq.1
  have h2 : gB α d (zpart m d q)≤1 := hq.2
  change gA α m (xpart m d (scaleC ε • q))+ε*gB α d (zpart m d (scaleC ε • q))≤1 ∧
    ε*gA α m (xpart m d (scaleC ε • q))+gB α d (zpart m d (scaleC ε • q))≤1
  rw [map_smul,map_smul,gA_smul α m hc.le,gB_smul α d hc.le]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h1 hc.le
    have hj := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε.le hc.le)
    nlinarith only [he,hh,hj]
  · have hh := mul_le_mul_of_nonneg_left h2 hc.le
    have hj := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.le hc.le)
    nlinarith only [he,hh,hj]

theorem K_body {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε) (m d : ℕ) :
    Body (K α ε m d) := by
  let f : Space m d→ℝ := fun p=>gA α m (xpart m d p)+ε*gB α d (zpart m d p)
  let g : Space m d→ℝ := fun p=>ε*gA α m (xpart m d p)+gB α d (zpart m d p)
  have hf : Continuous f := by
    unfold f
    exact ((rowMax_cont _).comp (xpart m d).continuous_of_finiteDimensional).add
      (continuous_const.mul ((rowMax_cont _).comp (zpart m d).continuous_of_finiteDimensional))
  have hg : Continuous g := by
    unfold g
    exact (continuous_const.mul ((rowMax_cont _).comp (xpart m d).continuous_of_finiteDimensional)).add
      ((rowMax_cont _).comp (zpart m d).continuous_of_finiteDimensional)
  have hclosed : IsClosed (K α ε m d) :=
    (isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const)
  refine ⟨(product_compact hα hα1 m d).of_isClosed_subset hclosed (K_subset_product hε.le m d),?_,?_⟩
  · intro p hp q hq a b ha hb hab
    have hpa : gA α m (xpart m d p)+ε*gB α d (zpart m d p)≤1 := hp.1
    have hpb : ε*gA α m (xpart m d p)+gB α d (zpart m d p)≤1 := hp.2
    have hqa : gA α m (xpart m d q)+ε*gB α d (zpart m d q)≤1 := hq.1
    have hqb : ε*gA α m (xpart m d q)+gB α d (zpart m d q)≤1 := hq.2
    have hA := rowMax_combo (aForm α m) (xpart m d p) (xpart m d q) ha hb
    have hB := rowMax_combo (bForm α d) (zpart m d p) (zpart m d q) ha hb
    change gA α m (a•xpart m d p+b•xpart m d q)≤a*gA α m (xpart m d p)+b*gA α m (xpart m d q) at hA
    change gB α d (a•zpart m d p+b•zpart m d q)≤a*gB α d (zpart m d p)+b*gB α d (zpart m d q) at hB
    change gA α m (xpart m d (a•p+b•q))+ε*gB α d (zpart m d (a•p+b•q))≤1 ∧
      ε*gA α m (xpart m d (a•p+b•q))+gB α d (zpart m d (a•p+b•q))≤1
    simp only [map_add,map_smul]
    constructor
    · have hB' := mul_le_mul_of_nonneg_left hB hε.le
      nlinarith only [hA,hB',mul_le_mul_of_nonneg_left hpa ha,mul_le_mul_of_nonneg_left hqa hb,hab]
    · have hA' := mul_le_mul_of_nonneg_left hA hε.le
      nlinarith only [hB,hA',mul_le_mul_of_nonneg_left hpb ha,mul_le_mul_of_nonneg_left hqb hb,hab]
  · let U : Set (Space m d) := {p | f p<1 ∧ g p<1}
    have hU : IsOpen U := (isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const)
    have hsub : U⊆K α ε m d := fun _ h=>⟨h.1.le,h.2.le⟩
    exact ⟨0,interior_mono hsub (by rw [hU.interior_eq]; change gA α m 0+ε*gB α d 0<1 ∧ ε*gA α m 0+gB α d 0<1; simp)⟩

theorem K_axis_A {α ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1) (m d : ℕ) {x : X m}
    (hx : x∈A α m) : ((x,0),0)∈K α ε m d := by
  change gA α m x+ε*gB α d 0≤1 ∧ ε*gA α m x+gB α d 0≤1
  simp only [gB_zero,mul_zero,add_zero]
  change gA α m x≤1 at hx
  exact ⟨hx,(mul_le_mul_of_nonneg_left hx hε).trans (by simpa using hε1)⟩

theorem K_axis_B {α ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1) (m d : ℕ) {z : Z d}
    (hz : z∈B α d) : ((0,z.1),z.2)∈K α ε m d := by
  change gA α m 0+ε*gB α d z≤1 ∧ ε*gA α m 0+gB α d z≤1
  simp only [gA_zero,zero_add,mul_zero]
  change gB α d z≤1 at hz
  exact ⟨(mul_le_mul_of_nonneg_left hz hε).trans (by simpa using hε1),hz⟩

theorem projection_A {α ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1) (m d : ℕ) :
    (xpart m d) '' K α ε m d=A α m := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (K_subset_product hε m d hp).1
  · intro hx
    exact ⟨((x,0),0),K_axis_A hε hε1 m d hx,rfl⟩

theorem projection_B {α ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1) (m d : ℕ) :
    (zpart m d) '' K α ε m d=B α d := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (K_subset_product hε m d hp).2
  · intro hz
    exact ⟨((0,z.1),z.2),K_axis_B hε hε1 m d hz,rfl⟩

theorem K_reflect {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0≤ε) (m d : ℕ)
    {p : Space m d} (hp : p∈K α ε m d) : (-α) • p∈K α ε m d := by
  have hA := gA_reflect hα hα1 m (xpart m d p)
  have hB := gB_reflect hα hα1 d (zpart m d p)
  change gA α m (xpart m d ((-α)•p))+ε*gB α d (zpart m d ((-α)•p))≤1 ∧
    ε*gA α m (xpart m d ((-α)•p))+gB α d (zpart m d ((-α)•p))≤1
  rw [map_smul,map_smul]
  exact ⟨(add_le_add hA (mul_le_mul_of_nonneg_left hB hε)).trans hp.1,
    (add_le_add (mul_le_mul_of_nonneg_left hA hε) hB).trans hp.2⟩

theorem feasible_projects {α ε β : ℝ} (hε : 0≤ε) (hε1 : ε≤1) {m d : ℕ} {p : Space m d}
    (hf : Feasible (K α ε m d) p β) : Feasible (A α m) (xpart m d p) β := by
  refine ⟨hf.1,?_⟩
  intro x hx
  have hh := hf.2 ((x,0),0) (K_axis_A hε hε1 m d hx)
  have h := (K_subset_product hε m d hh).1
  rw [map_sub,map_smul,map_smul] at h
  exact h

theorem K_exact {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε) (hε1 : ε≤1)
    {m d : ℕ} (hm : 0<m) (hma : 1≤(m:ℝ)*α) : ExactUnique (K α ε m d) α := by
  refine ⟨by change gA α m 0+ε*gB α d 0≤1 ∧ ε*gA α m 0+gB α d 0≤1; simp,⟨hα.le,?_⟩,?_,?_⟩
  · intro x hx
    have he : (1+α) • (0:Space m d)-α • x=(-α) • x := by simp
    rw [he]
    exact K_reflect hα hα1 hε.le m d hx
  · intro p hp β hf
    exact A_symmetry_bound hα hm hma (feasible_projects hε.le hε1 hf)
  · intro p hp hf
    have hx : xpart m d p=0 := A_symmetry_unique hα hm hma (feasible_projects hε.le hε1 hf)
    let a := contact m none
    have ha : a∈A α m := contact_mem hα hm hma none
    have hunit := contact_unit_gauge hα hα1 hm hma none
    have hh := hf.2 ((a,0),0) (K_axis_A hε.le hε1 m d ha)
    have h1 := hh.1
    change gA α m (xpart m d ((1+α)•p-α•((a,0),0)))+
      ε*gB α d (zpart m d ((1+α)•p-α•((a,0),0)))≤1 at h1
    rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,hx] at h1
    change gA α m ((1+α)•(0:X m)-α•a)+ε*gB α d ((1+α)•zpart m d p-α•(0:Z d))≤1 at h1
    simp only [smul_zero,zero_sub,sub_zero,←neg_smul] at h1
    rw [hunit] at h1
    have hz0 : gB α d ((1+α)•zpart m d p)=0 := by
      have hh := gB_nonneg α d ((1+α)•zpart m d p)
      by_contra hn
      have hpos : 0<gB α d ((1+α)•zpart m d p) := lt_of_le_of_ne hh (Ne.symm hn)
      linarith [mul_pos hε hpos]
    have hz1 := (gB_eq_zero hα d).mp hz0
    have hz : zpart m d p=0 := by
      rcases smul_eq_zero.mp hz1 with h|h
      · linarith
      · exact h
    exact Prod.ext (Prod.ext hx (congrArg (fun z : Z d=>z.1) hz)) (congrArg (fun z : Z d=>z.2) hz)

abbrev KIndex (m d : ℕ) := AIndex m × BIndex d × Bool

def kForm (α ε : ℝ) (m d : ℕ) (i : KIndex m d) : Space m d→ₗ[ℝ]ℝ :=
  if i.2.2 then (aForm α m i.1).comp (xpart m d) + ε • (bForm α d i.2.1).comp (zpart m d)
  else ε • (aForm α m i.1).comp (xpart m d) + (bForm α d i.2.1).comp (zpart m d)

theorem K_rows {α ε : ℝ} (hε : 0≤ε) (m d : ℕ) (p : Space m d) :
    p∈K α ε m d ↔ ∀ i,kForm α ε m d i p≤1 := by
  constructor
  · intro hp i
    rcases i with ⟨i,j,b⟩
    cases b
    · change ε*aForm α m i (xpart m d p)+bForm α d j (zpart m d p)≤1
      exact (add_le_add (mul_le_mul_of_nonneg_left (row_le_max (aForm α m) _ i) hε)
        (row_le_max (bForm α d) _ j)).trans hp.2
    · change aForm α m i (xpart m d p)+ε*bForm α d j (zpart m d p)≤1
      exact (add_le_add (row_le_max (aForm α m) _ i)
        (mul_le_mul_of_nonneg_left (row_le_max (bForm α d) _ j) hε)).trans hp.1
  · intro hp
    obtain ⟨i,hi⟩ := row_max_attains (aForm α m) (xpart m d p)
    obtain ⟨j,hj⟩ := row_max_attains (bForm α d) (zpart m d p)
    have h1 := hp (i,j,true)
    have h2 := hp (i,j,false)
    change aForm α m i (xpart m d p)+ε*bForm α d j (zpart m d p)≤1 at h1
    change ε*aForm α m i (xpart m d p)+bForm α d j (zpart m d p)≤1 at h2
    change rowMax (aForm α m) (xpart m d p)+ε*rowMax (bForm α d) (zpart m d p)≤1 ∧
      ε*rowMax (aForm α m) (xpart m d p)+rowMax (bForm α d) (zpart m d p)≤1
    rw [hi,hj]
    exact ⟨h1,h2⟩

theorem K_polytope {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε) (m d : ℕ) :
    Polytope (K α ε m d) := by
  classical
  refine ⟨(K_body hα hα1 hε m d).1,Finset.univ.image (kForm α ε m d),?_⟩
  ext p
  rw [K_rows hε.le]
  constructor
  · intro h
    change ∀ f∈Finset.univ.image (kForm α ε m d),f p≤1
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact h i
  · intro h i
    exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem rat_kForm {α ε : ℝ} (hα : RatReal α) (hε : RatReal ε) {m d : ℕ} (i : KIndex m d)
    {p : Space m d} (hx : ∀ j,RatReal (p.1.1 j)) (hy : ∀ j,RatReal (p.1.2 j)) (hs : RatReal p.2) :
    RatReal (kForm α ε m d i p) := by
  rcases i with ⟨i,j,b⟩
  have h1 : RatReal (aForm α m i (xpart m d p)) := rat_aForm hα i hx
  have h2 : RatReal (bForm α d j (zpart m d p)) := rat_bForm hα j hy hs
  cases b
  · change RatReal (ε*aForm α m i (xpart m d p)+bForm α d j (zpart m d p))
    exact rat_add (rat_mul hε h1) h2
  · change RatReal (aForm α m i (xpart m d p)+ε*bForm α d j (zpart m d p))
    exact rat_add h1 (rat_mul hε h2)

theorem K_rational {α ε : ℝ} (hα : 0<α) (hα1 : α≤1) (hε : 0<ε)
    (hra : RatReal α) (hre : RatReal ε) (m d : ℕ) : RationalPolytope (K α ε m d) := by
  classical
  refine ⟨(K_body hα hα1 hε m d).1,Finset.univ.image (kForm α ε m d),?_,?_⟩
  · ext p
    rw [K_rows hε.le]
    constructor
    · intro h f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact h i
    · intro h i; exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    refine ⟨?_,?_,?_⟩
    · intro j
      apply rat_kForm hra hre i
      · intro l; change RatReal (if l=j then 1 else 0); split_ifs <;> first | exact rat_one | exact rat_zero
      · intro l; exact rat_zero
      · exact rat_zero
    · intro j
      apply rat_kForm hra hre i
      · intro l; exact rat_zero
      · intro l; change RatReal (if l=j then 1 else 0); split_ifs <;> first | exact rat_one | exact rat_zero
      · exact rat_zero
    · apply rat_kForm hra hre i
      · intro l; exact rat_zero
      · intro l; exact rat_zero
      · exact rat_one

#print axioms K_exact
#print axioms K_rational
end
end BF
