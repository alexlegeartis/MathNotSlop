import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic

namespace DY
open Finset Function
noncomputable section

abbrev Label (N:ℕ) := Fin N
abbrev Perm (N:ℕ) := Equiv.Perm (Label N)

def enum {N:ℕ} (W:Finset (Label N)) : Fin W.card ↪o Label N := W.orderEmbOfFin rfl

theorem enum_mem {N} (W:Finset (Label N)) (j:Fin W.card) : enum W j∈W :=
  W.orderEmbOfFin_mem rfl j

theorem enum_surj {N} {W:Finset (Label N)} {a:Label N} (ha:a∈W) :
    ∃j:Fin W.card,enum W j=a := by
  let j:Fin W.card:=(W.orderIsoOfFin rfl).symm ⟨a,ha⟩
  refine ⟨j,?_⟩
  exact congrArg Subtype.val ((W.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)

def countLT {N} (W:Finset (Label N)) (a:Label N) : ℕ := (W.filter (·<a)).card
def countLE {N} (W:Finset (Label N)) (a:Label N) : ℕ := (W.filter (·≤a)).card

theorem countLT_enum {N} (W:Finset (Label N)) (j:Fin W.card) :
    countLT W (enum W j)=j.val := by
  have he:(Finset.Iio j).image (enum W)=W.filter (·<enum W j):=by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      exact mem_filter.mpr ⟨enum_mem W i,(enum W).strictMono (mem_Iio.mp hi)⟩
    · intro ha
      obtain ⟨ha,hlt⟩:=mem_filter.mp ha
      obtain ⟨i,rfl⟩:=enum_surj ha
      exact mem_image.mpr ⟨i,mem_Iio.mpr ((enum W).lt_iff_lt.mp hlt),rfl⟩
  rw [countLT,←he,card_image_of_injective _ (enum W).injective,Fin.card_Iio]

theorem countLE_enum {N} (W:Finset (Label N)) (j:Fin W.card) :
    countLE W (enum W j)=j.val+1 := by
  have he:(Finset.Iic j).image (enum W)=W.filter (·≤enum W j):=by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      exact mem_filter.mpr ⟨enum_mem W i,(enum W).monotone (mem_Iic.mp hi)⟩
    · intro ha
      obtain ⟨ha,hlt⟩:=mem_filter.mp ha
      obtain ⟨i,rfl⟩:=enum_surj ha
      exact mem_image.mpr ⟨i,mem_Iic.mpr ((enum W).le_iff_le.mp hlt),rfl⟩
  rw [countLE,←he,card_image_of_injective _ (enum W).injective,Fin.card_Iic]

theorem countLT_compl {N} (W:Finset (Label N)) (a:Label N) :
    countLT W a + countLT Wᶜ a=a.val := by
  have he:W.filter (·<a)=(Finset.Iio a).filter (·∈W):=by ext b; simp [and_comm]
  have hc:Wᶜ.filter (·<a)=(Finset.Iio a).filter (·∉W):=by ext b; simp [and_comm]
  rw [countLT,countLT,he,hc,card_filter_add_card_filter_not,Fin.card_Iio]

theorem countLE_compl {N} (W:Finset (Label N)) (a:Label N) :
    countLE W a + countLE Wᶜ a=a.val+1 := by
  have he:W.filter (·≤a)=(Finset.Iic a).filter (·∈W):=by ext b; simp [and_comm]
  have hc:Wᶜ.filter (·≤a)=(Finset.Iic a).filter (·∉W):=by ext b; simp [and_comm]
  rw [countLE,countLE,he,hc,card_filter_add_card_filter_not,Fin.card_Iic]

/-- Comparison with the number of earlier values in a class. -/
theorem count_rank_compare {N} {W:Finset (Label N)} {a b:Label N} (ha:a∈W) :
    a<b ↔ countLE W a≤countLT W b := by
  constructor
  · intro h
    apply card_le_card
    intro x hx
    obtain ⟨hx,hxa⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hxa.trans_lt h⟩
  · intro h
    by_contra! hab
    have hs:W.filter (·<b) ⊂ W.filter (·≤a):=by
      apply lt_of_le_of_ne
      · intro x hx
        obtain ⟨hx,hxb⟩:=mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hxb.le.trans hab⟩
      · intro he
        have hmem:a∈W.filter (·≤a):=mem_filter.mpr ⟨ha,le_rfl⟩
        rw [←he] at hmem
        exact (not_lt_of_ge hab) ((mem_filter.mp hmem).2)
    exact (not_lt_of_ge h) (card_lt_card hs)

/-- Order-preserving bijection between finite subsets of equal size. -/
def matchSet {N} (W I:Finset (Label N)) (h:W.card=I.card) : W ≃o I :=
  (W.orderIsoOfFin rfl).symm.trans (I.orderIsoOfFin h.symm)

theorem matchSet_enum {N} (W I:Finset (Label N)) (h:W.card=I.card) (j:Fin W.card) :
    ((matchSet W I h (W.orderIsoOfFin rfl j):I):Label N)=I.orderEmbOfFin h.symm j := by
  simp [matchSet,Finset.coe_orderIsoOfFin_apply]

/-- The two parts of a finite set and its complement partition the
ambient type (the membership complement is not definitionally equal). -/
def compEquiv {N} (W:Finset (Label N)) :
    {a:Label N // a∉W} ≃ ↥(Wᶜ : Finset (Label N)) where
  toFun a:=⟨a.val,mem_compl.mpr a.prop⟩
  invFun a:=⟨a.val,mem_compl.mp a.prop⟩
  left_inv _:=rfl
  right_inv _:=rfl

def part {N} (W:Finset (Label N)) :
    W ⊕ ↥(Wᶜ : Finset (Label N)) ≃ Label N :=
  (Equiv.sumCongr (Equiv.refl _) (compEquiv W).symm).trans (Equiv.sumCompl (fun a=>a∈W))

theorem part_inl {N} (W:Finset (Label N)) (a:W) : part W (Sum.inl a)=a.val:=rfl
theorem part_inr {N} (W:Finset (Label N)) (a:↥(Wᶜ : Finset (Label N))) :
    part W (Sum.inr a)=a.val:=rfl

theorem countLT_orderEmb {N k} (W:Finset (Label N)) (h:W.card=k) (j:Fin k) :
    countLT W (W.orderEmbOfFin h j)=j.val := by subst k; exact countLT_enum W j

theorem countLE_orderEmb {N k} (W:Finset (Label N)) (h:W.card=k) (j:Fin k) :
    countLE W (W.orderEmbOfFin h j)=j.val+1 := by subst k; exact countLE_enum W j

theorem matchSet_unique {N} (W I:Finset (Label N)) (h:W.card=I.card) (p:Label N→Label N)
    (hp:∀a∈W,p a∈I) (hm:∀a b,a∈W→b∈W→a<b→p a<p b) (a:W) :
    p a.val=(matchSet W I h a).val := by
  let j:Fin W.card:=(W.orderIsoOfFin rfl).symm a
  have hj:W.orderIsoOfFin rfl j=a:=(W.orderIsoOfFin rfl).apply_symm_apply _
  have he: (fun i:Fin W.card=>p (enum W i))=I.orderEmbOfFin h.symm :=
    Finset.orderEmbOfFin_unique _ (fun i=>hp _ (enum_mem W i))
      (fun i l hil=>hm _ _ (enum_mem W i) (enum_mem W l) ((enum W).strictMono hil))
  rw [←hj,matchSet_enum W I h j]
  exact congrFun he j

/-- Joining the two increasing bijections gives a permutation,
viewed throughout as value -> position. -/
def matchPerm {N} (W I:Finset (Label N)) (h:W.card=I.card) : Perm N := by
  classical
  have hc:Wᶜ.card=Iᶜ.card:=by simp [card_compl,h]
  exact (part W).symm.trans ((Equiv.sumCongr (matchSet W I h).toEquiv
    (matchSet Wᶜ Iᶜ hc).toEquiv).trans (part I))

theorem matchPerm_mem {N} (W I:Finset (Label N)) (h:W.card=I.card) {a:Label N} (ha:a∈W) :
    matchPerm W I h a=(matchSet W I h ⟨a,ha⟩:I).val := by
  classical
  unfold matchPerm
  have he:(part W).symm a=Sum.inl ⟨a,ha⟩:=by
    apply (part W).injective
    simp [part_inl]
  rw [Equiv.trans_apply,he]
  simp [part_inl]

theorem matchPerm_notMem {N} (W I:Finset (Label N)) (h:W.card=I.card) {a:Label N} (ha:a∉W) :
    matchPerm W I h a=(matchSet Wᶜ Iᶜ (by simp [card_compl,h]) ⟨a,mem_compl.mpr ha⟩:↥(Iᶜ : Finset (Label N))).val := by
  classical
  unfold matchPerm
  have he:(part W).symm a=Sum.inr ⟨a,mem_compl.mpr ha⟩:=by
    apply (part W).injective
    simp [part_inr]
  rw [Equiv.trans_apply,he]
  simp [part_inr]

theorem matchPerm_class {N} (W I:Finset (Label N)) (h:W.card=I.card) (a:Label N) :
    matchPerm W I h a∈I↔a∈W := by
  by_cases ha:a∈W
  · rw [matchPerm_mem W I h ha]
    exact iff_of_true (Subtype.property _) ha
  · rw [matchPerm_notMem W I h ha]
    have hi:(matchSet Wᶜ Iᶜ (by simp [card_compl,h]) ⟨a,by simpa using ha⟩:↥(Iᶜ : Finset (Label N))).val∉I:=by
      exact mem_compl.mp (matchSet Wᶜ Iᶜ (by simp [card_compl,h]) ⟨a,mem_compl.mpr ha⟩:↥(Iᶜ : Finset (Label N))).prop
    exact iff_of_false hi ha

theorem matchPerm_mono {N} (W I:Finset (Label N)) (h:W.card=I.card) {a b:Label N}
    (ha:a∈W) (hb:b∈W) (hab:a<b) : matchPerm W I h a<matchPerm W I h b := by
  rw [matchPerm_mem W I h ha,matchPerm_mem W I h hb]
  exact (matchSet W I h).strictMono (show (⟨a,ha⟩:W)<⟨b,hb⟩ from hab)

theorem matchPerm_mono_compl {N} (W I:Finset (Label N)) (h:W.card=I.card) {a b:Label N}
    (ha:a∉W) (hb:b∉W) (hab:a<b) : matchPerm W I h a<matchPerm W I h b := by
  rw [matchPerm_notMem W I h ha,matchPerm_notMem W I h hb]
  exact (matchSet Wᶜ Iᶜ (by simp [card_compl,h])).strictMono (show (⟨a,by simpa using ha⟩:↥(Wᶜ : Finset (Label N)))<⟨b,by simpa using hb⟩ from hab)

end
end DY
