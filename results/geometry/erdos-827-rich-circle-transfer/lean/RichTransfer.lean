import MainBound
import Mathlib.Analysis.Real.Sqrt

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

def rescale (u : ℝ) (a : Point) : Point := (u*a.1,u*a.2)

theorem rescale_dist (u : ℝ) (a b : Point) :
    squareDist (rescale u a) (rescale u b)=u^2*squareDist a b := by
  unfold squareDist rescale
  dsimp
  ring

theorem rescale_det (u : ℝ) (a b c : Point) :
    detTriangle (rescale u a) (rescale u b) (rescale u c)=u^2*detTriangle a b c := by
  unfold detTriangle rescale
  dsimp
  ring

theorem rescale_inj {u : ℝ} (h : u≠0) : Function.Injective (rescale u) := by
  intro a b e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (mul_left_cancel₀ h e1) (mul_left_cancel₀ h e2)

theorem triangle_circle (p : Fin n → Point)
    (g : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    {T : Finset (Fin n)} (hT : T.card=3) :
    ∃ c, isCircle p T c (actualRadiusSq p T) := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨c,a,b,d⟩:=radius_is_derived p g x y z hxy hxz hyz
  refine ⟨c,fun i hi => ?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> assumption

def triplesOf (p : Fin n → Point) (r : ℝ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun S => actualRadiusSq p S=r)

def UnitBound (n u : ℕ) : Prop :=
  ∀ (p : Fin n → Point),
    Function.Injective p →
    (∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0) →
    (∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) →
    ∀ C : Finset Point,
      (∀ c ∈ C, 3≤(Finset.univ.filter (fun z => squareDist c (p z)=1)).card) → C.card≤u

theorem radius_multiplicity_bound (p : Fin n → Point) (r : ℝ) {u : ℕ} (hB : UnitBound n u)
    (inj : Function.Injective p)
    (g : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) :
    (triplesOf p r).card≤u := by
  classical
  by_cases he : (triplesOf p r).Nonempty
  · have size {S} (hs : S∈triplesOf p r) : S.card=3 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    have exC (S) (hs : S∈triplesOf p r) : ∃ c, isCircle p S c r := by
      rw [←(Finset.mem_filter.mp hs).2]
      exact triangle_circle p g (size hs)
    let cent (S : {S // S∈triplesOf p r}) : Point := Classical.choose (exC S.val S.property)
    have hcent (S : {S // S∈triplesOf p r}) : isCircle p S.val (cent S) r :=
      Classical.choose_spec (exC S.val S.property)
    obtain ⟨S,hS⟩ := he
    obtain ⟨i,j,k,hij,hik,hjk,hset⟩ := Finset.card_eq_three.mp (size hS)
    have hr : 0<r := by
      have hi : i∈S := by simp [hset]
      have hj : j∈S := by simp [hset]
      have hI := hcent ⟨S,hS⟩ i hi
      have hJ := hcent ⟨S,hS⟩ j hj
      unfold squareDist at hI hJ
      by_contra! h
      apply hij
      apply inj
      have zz (a b : ℝ) (H : a^2+b^2=r) : a=0 ∧ b=0 := by
        have ha : a^2=0 := by nlinarith only [H,h,sq_nonneg a,sq_nonneg b]
        have hb : b^2=0 := by nlinarith only [H,h,sq_nonneg a,sq_nonneg b]
        exact ⟨(mul_self_eq_zero.mp (by simpa [pow_two] using ha)),(mul_self_eq_zero.mp (by simpa [pow_two] using hb))⟩
      obtain ⟨hoi,hti⟩ := zz _ _ hI
      obtain ⟨hoj,htj⟩ := zz _ _ hJ
      exact Prod.ext ((sub_eq_zero.mp hoi).symm.trans (sub_eq_zero.mp hoj))
        ((sub_eq_zero.mp hti).symm.trans (sub_eq_zero.mp htj))
    let s := (Real.sqrt r)⁻¹
    have hs : s≠0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hr)
    have hs2 : s^2*r=1 := by
      dsimp [s]
      rw [inv_pow,Real.sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']
    let q := rescale s ∘ p
    have qinj : Function.Injective q := (rescale_inj hs).comp inj
    have qg : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (q i) (q j) (q k) ≠0 := by
      intro i j k a b c
      dsimp [q]
      rw [rescale_det]
      exact mul_ne_zero (pow_ne_zero _ hs) (g i j k a b c)
    have qfour : ∀ c r', (Finset.univ.filter (fun z => squareDist c (q z)=r')).card≤3 := by
      intro c r'
      have hscale : rescale s (rescale s⁻¹ c) = c := by
        ext <;> dsimp [rescale] <;> rw [←mul_assoc,mul_inv_cancel₀ hs,one_mul]
      apply (Finset.card_le_card (t:=Finset.univ.filter
        fun z => squareDist (rescale s⁻¹ c) (p z)=r'/s^2) _).trans (noFour _ _)
      intro z hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(eq_div_iff (pow_ne_zero _ hs)).2 ?_⟩
      have hv := (Finset.mem_filter.mp hz).2
      change squareDist c (rescale s (p z))=r' at hv
      rw [←hscale,rescale_dist] at hv
      simpa [mul_comm] using hv
    let f (S : {S // S∈triplesOf p r}) := rescale s (cent S)
    let centers := (triplesOf p r).attach.image f
    have finj : Function.Injective f := by
      intro A B hab
      have eqc := rescale_inj hs hab
      have hsub (S : {S // S∈triplesOf p r}) (heq : cent S=cent A) :
          S.val ⊆ Finset.univ.filter (fun z => squareDist (cent A) (p z)=r) := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq ▸ hcent S z hz⟩
      let F := Finset.univ.filter (fun z => squareDist (cent A) (p z)=r)
      have hA : A.val=F := Finset.eq_of_subset_of_card_le (hsub A rfl) (by rw [size A.property]; exact noFour _ _)
      have hB' : B.val=F := Finset.eq_of_subset_of_card_le (hsub B eqc.symm) (by rw [size B.property]; exact noFour _ _)
      exact Subtype.ext (hA.trans hB'.symm)
    have hb := hB q qinj qg qfour centers (by
      intro c hc
      obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hc
      rw [←size S.property]
      apply Finset.card_le_card
      intro z hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change squareDist (rescale s (cent S)) (rescale s (p z))=1
      rw [rescale_dist,hcent S z hz,hs2])
    simpa only [centers,Finset.card_image_of_injective _ finj,Finset.card_attach] using hb
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

#print axioms radius_multiplicity_bound
end
end OSP.Erdos827
