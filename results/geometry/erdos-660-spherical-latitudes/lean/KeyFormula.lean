import ArithmeticLatitudes
namespace OSP.Erdos660

def absSignature {ι : Type*} (z : ι→ℚ) (p : ι×ι) : ℚ×ℚ×ℚ :=
  (min |z p.1| |z p.2|, max |z p.1| |z p.2|, z p.1*z p.2)

theorem symm_root_pair {a b c d : ℚ}
    (hS : a+b=c+d) (hP : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have H : (a-c)*(a-d)=0 := by linear_combination a*hS - hP
  rcases mul_eq_zero.mp H with hc|hd
  · have E := sub_eq_zero.mp hc
    exact .inl ⟨E,by linarith⟩
  · have E := sub_eq_zero.mp hd
    exact .inr ⟨E,by linarith⟩

theorem abs_pair_signature {a b c d : ℚ}
    (hS : a^2+b^2=c^2+d^2) (hP : a*b=c*d) :
    min |a| |b|=min |c| |d| ∧ max |a| |b|=max |c| |d| := by
  have P : a^2*b^2=c^2*d^2 := by
    rw [←mul_pow,←mul_pow,hP]
  have ha {x y : ℚ} (H : x^2=y^2) : |x|=|y| := by
    have h : (|x|-|y|)*(|x|+|y|)=0 := by
      nlinarith only [sq_abs x,sq_abs y,H]
    rcases mul_eq_zero.mp h with h|h
    · exact sub_eq_zero.mp h
    · linarith [abs_nonneg x,abs_nonneg y]
  rcases symm_root_pair hS P with ⟨e,f⟩|⟨e,f⟩
  · simp [ha e,ha f]
  · rw [ha e,ha f,min_comm,max_comm]
    exact ⟨rfl,rfl⟩

theorem arithmetic_key_eq_signature {ι : Type*} (R z : ι→ℚ)
    (hs : ∀ i,(R i)^2+(z i)^2=1) (hr : ∀ i,0<R i)
    (a b : ι×ι) :
    pairKey R z a=pairKey R z b ↔ absSignature z a=absSignature z b := by
  have Amp (p : ι×ι) : (R p.1*R p.2)^2=1-((z p.1)^2+(z p.2)^2)+(z p.1*z p.2)^2 := by
    rw [mul_pow,mul_pow]
    have H₁ : (R p.1)^2=1-(z p.1)^2 := by linarith only [hs p.1]
    have H₂ : (R p.2)^2=1-(z p.2)^2 := by linarith only [hs p.2]
    rw [H₁,H₂]
    ring
  constructor
  · intro h
    have hC := congrArg Prod.fst h
    have hA := congrArg Prod.snd h
    simp only [pairKey] at hC hA
    have hP : z a.1*z a.2=z b.1*z b.2 := by linarith only [hC]
    have hQ := congrArg (fun x:ℚ => x^2) hA
    have hP' := congrArg (fun x:ℚ => x^2) hP
    have hS : (z a.1)^2+(z a.2)^2=(z b.1)^2+(z b.2)^2 := by
      linear_combination Amp a - Amp b - hQ + hP'
    obtain ⟨hmin,hmax⟩ := abs_pair_signature hS hP
    exact Prod.ext hmin (Prod.ext hmax hP)
  · intro h
    have hmin := congrArg Prod.fst h
    have hmax := congrArg (fun x : ℚ×ℚ×ℚ => x.2.1) h
    have hP := congrArg (fun x : ℚ×ℚ×ℚ => x.2.2) h
    simp only [absSignature] at hmin hmax hP
    have hm (x y : ℚ) : (min |x| |y|)^2+(max |x| |y|)^2=x^2+y^2 := by
      rcases le_total |x| |y| with e|e
      · rw [min_eq_left e,max_eq_right e,sq_abs,sq_abs]
      · rw [min_eq_right e,max_eq_left e,sq_abs,sq_abs,add_comm]
    have hS : (z a.1)^2+(z a.2)^2=(z b.1)^2+(z b.2)^2 := by
      rw [←hm (z a.1) (z a.2),←hm (z b.1) (z b.2),hmin,hmax]
    have hP' := congrArg (fun x:ℚ => x^2) hP
    have hQ : (R a.1*R a.2)^2=(R b.1*R b.2)^2 := by
      linear_combination Amp a - Amp b - hS + hP'
    have Aplus : 0<R a.1*R a.2+R b.1*R b.2 := add_pos (mul_pos (hr _) (hr _)) (mul_pos (hr _) (hr _))
    have E : (R a.1*R a.2-R b.1*R b.2)*(R a.1*R a.2+R b.1*R b.2)=0 := by linear_combination hQ
    exact Prod.ext (by change 2-2*z a.1*z a.2=2-2*z b.1*z b.2; linarith only [hP])
      (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right Aplus.ne'))

#print axioms arithmetic_key_eq_signature
end OSP.Erdos660

namespace OSP.Erdos660
noncomputable def signedHeights (S : Finset ℚ) : Finset (ℚ×ℚ×ℚ) := by
  classical
  exact (S.product S).image (fun p => absSignature id p)

theorem key_card_signature {ι : Type*} [Fintype ι] (R z : ι→ℚ)
    (hs : ∀ i,(R i)^2+(z i)^2=1) (hr : ∀ i,0<R i) :
    (arithmeticKeys R z).card=(signedHeights ((Finset.univ:Finset ι).image z)).card := by
  classical
  let A := arithmeticKeys R z
  let B := signedHeights ((Finset.univ:Finset ι).image z)
  have eqr (p q : ι×ι) := arithmetic_key_eq_signature R z hs hr p q
  have ap : ∀ a∈A,∃ p : ι×ι,pairKey R z p=a := by
    intro a ha
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp ha
    exact ⟨p,hp⟩
  have pp : ∀ p : ι×ι,pairKey R z p∈A := fun p =>
    Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  let f (a : ℚ×ℚ) : ℚ×ℚ×ℚ :=
    if h : a∈A then absSignature z (Classical.choose (ap a h)) else (0,0,0)
  have fx (p : ι×ι) : f (pairKey R z p)=absSignature z p := by
    dsimp only [f]
    rw [dif_pos (pp p)]
    exact (eqr _ _).mp (Classical.choose_spec (ap _ (pp p)))
  have fval {a : ℚ×ℚ} (ha : a∈A) :
      f a=absSignature z (Classical.choose (ap a ha)) := by exact dif_pos ha
  have inj : Set.InjOn f A := by
    intro a ha b hb e
    rw [fval ha,fval hb] at e
    exact (Classical.choose_spec (ap a ha)).symm.trans
      (((eqr _ _).mpr e).trans (Classical.choose_spec (ap b hb)))
  have HE : A.image f=B := by
    ext w
    constructor
    · intro hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
      rw [fval ha]
      let p := Classical.choose (ap a ha)
      exact Finset.mem_image.mpr ⟨(z p.1,z p.2),Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,rfl⟩,
        Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩⟩,rfl⟩
    · intro hw
      obtain ⟨p,hp,hpw⟩ := Finset.mem_image.mp hw
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
      refine Finset.mem_image.mpr ⟨pairKey R z (i,j),pp _,?_⟩
      rw [fx]
      simpa [absSignature,←hi,←hj] using hpw
  have hf := Finset.card_image_of_injOn inj
  rw [HE] at hf
  exact hf.symm

#print axioms key_card_signature
end OSP.Erdos660

namespace OSP.Erdos660
def positiveLevels (S : Finset ℚ) : Finset ℚ :=
  (S.image abs).filter (fun a=>0<a)
def singleLevels (S : Finset ℚ) : Finset ℚ :=
  (positiveLevels S).filter (fun a=>¬(a∈S ∧ -a∈S))
def increasingPairs (S : Finset ℚ) : Finset (ℚ×ℚ) :=
  (S.product S).filter (fun ab => ab.1<ab.2)

theorem mem_signedHeights {S : Finset ℚ} {p : ℚ×ℚ×ℚ} :
    p∈signedHeights S ↔ ∃ x∈S,∃ y∈S,p=(min |x| |y|,max |x| |y|,x*y) := by
  classical
  constructor
  · intro h
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hq
    exact ⟨q.1,hx,q.2,hy,hqp.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem abs_eq_of_pos_or_neg {x a : ℚ} (ha : 0≤a) :
    |x|=a ↔ x=a ∨ x= -a := by
  simpa only [abs_of_nonneg ha] using (abs_eq_abs : |x|=|a| ↔ x=a ∨ x= -a)

theorem level_mem {S : Finset ℚ} {a : ℚ} :
    a∈positiveLevels S ↔ 0<a ∧ (a∈S ∨ -a∈S) := by
  classical
  constructor
  · intro h
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hh
    rcases (abs_eq_of_pos_or_neg hp.le).mp he with hh|hh
    · exact ⟨hp,.inl (hh ▸ hx)⟩
    · exact ⟨hp,.inr (hh ▸ hx)⟩
  · rintro ⟨h,hs|hs⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,hs,abs_of_pos h⟩,h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨-a,hs,by simp [abs_of_pos h]⟩,h⟩

theorem of_same_abs {x y : ℚ} (h : |x|=|y|) : y=x ∨ y= -x := by
  exact abs_eq_abs.mp h.symm

def diagonalKey (S : Finset ℚ) (x : ℚ) : ℚ×ℚ×ℚ :=
  (|x|,|x|,if x<0 ∧ -x∈S then -(x*x) else x*x)

theorem diagonal_count (S : Finset ℚ) :
    ((signedHeights S).filter fun w=>w.1=w.2.1).card = S.card := by
  classical
  let f := diagonalKey S
  have Jin : Set.InjOn f S := by
    intro x hx y hy h
    have h₀ : |x|=|y| := congrArg Prod.fst h
    rcases of_same_abs h₀ with e|e
    · exact e.symm
    subst y
    change x∈S at hx
    change -x∈S at hy
    have h₁ := congrArg (fun x : ℚ×ℚ×ℚ => x.2.2) h
    change (if x<0 ∧ -x∈S then -(x*x) else x*x) =
      (if -x<0 ∧ -(-x)∈S then -((-x)*(-x)) else (-x)*(-x)) at h₁
    rcases lt_trichotomy x 0 with hh|hh|hh
    · have hneg : ¬ -x<0 := by linarith
      simp [hh,hneg,hy] at h₁
      nlinarith only [h₁,sq_pos_of_ne_zero (ne_of_lt hh)]
    · simp [hh]
    · have hneg : -x<0 := by linarith
      simp [not_lt_of_ge hh.le,hneg,hx] at h₁
      nlinarith only [h₁,sq_pos_of_ne_zero (ne_of_gt hh)]
  have E : S.image f=(signedHeights S).filter fun w=>w.1=w.2.1 := by
    ext w
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_filter.mpr ⟨?_,rfl⟩
      by_cases hh : x<0 ∧ -x∈S
      · exact mem_signedHeights.mpr ⟨x,hx,-x,hh.2,by simp [f,diagonalKey,hh]⟩
      · exact mem_signedHeights.mpr ⟨x,hx,x,hx,by simp [f,diagonalKey,hh]⟩
    · intro h
      obtain ⟨hw,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_signedHeights.mp hw
      change min |x| |y|=max |x| |y| at hd
      have Habs : |x|=|y| := by
        rcases le_total |x| |y| with e|e
        · rwa [min_eq_left e,max_eq_right e] at hd
        · rw [min_eq_right e,max_eq_left e] at hd
          exact hd.symm
      rcases of_same_abs Habs with e|e
      · subst y
        by_cases h : x<0 ∧ -x∈S
        · refine Finset.mem_image.mpr ⟨-x,h.2,?_⟩
          have H : ¬ -x<0 := by linarith [h.1]
          simp [f,diagonalKey,H]
        · exact Finset.mem_image.mpr ⟨x,hx,by simp [f,diagonalKey,h]⟩
      · subst y
        rcases lt_trichotomy x 0 with hh|hh|hh
        · exact Finset.mem_image.mpr ⟨x,hx,by simp [f,diagonalKey,hh,hy]⟩
        · exact Finset.mem_image.mpr ⟨x,hx,by simp [f,diagonalKey,hh]⟩
        · exact Finset.mem_image.mpr ⟨-x,hy,by simp [f,diagonalKey,show -x<0 by linarith,hx]⟩
  rw [←E,Finset.card_image_of_injOn Jin]

#print axioms diagonal_count
end OSP.Erdos660

namespace OSP.Erdos660

def sameSign (S : Finset ℚ) (a b : ℚ) : Prop :=
  (a∈S ∧ b∈S) ∨ (-a∈S ∧ -b∈S)
def oppSign (S : Finset ℚ) (a b : ℚ) : Prop :=
  (a∈S ∧ -b∈S) ∨ (-a∈S ∧ b∈S)

theorem sign_options {S : Finset ℚ} {a b : ℚ}
    (ha : a∈positiveLevels S) (hb : b∈positiveLevels S) :
    (sameSign S a b ∨ oppSign S a b) ∧
    ((sameSign S a b ∧ oppSign S a b) ↔ ¬(a∈singleLevels S ∧ b∈singleLevels S)) := by
  classical
  have ha' := (level_mem.mp ha).2
  have hb' := (level_mem.mp hb).2
  simp only [sameSign,oppSign,singleLevels,Finset.mem_filter,ha,hb,true_and]
  tauto

theorem mem_off_iff {S : Finset ℚ} {a b c : ℚ} (ha : 0<a) (hab : a<b) :
    (a,b,c)∈signedHeights S ↔
      (c=a*b ∧ sameSign S a b) ∨ (c= -(a*b) ∧ oppSign S a b) := by
  constructor
  · rintro h
    obtain ⟨x,hx,y,hy,H⟩ := mem_signedHeights.mp h
    have H₁ := congrArg Prod.fst H
    have H₂ := congrArg (fun p : ℚ×ℚ×ℚ => p.2.1) H
    have H₃ := congrArg (fun p : ℚ×ℚ×ℚ => p.2.2) H
    change c=x*y at H₃
    have test (X Y : ℚ) (hx : X∈S) (hy : Y∈S) (hx' : |X|=a) (hy' : |Y|=b)
        (e : c=X*Y) : (c=a*b ∧ sameSign S a b) ∨ (c= -(a*b) ∧ oppSign S a b) := by
      have hb := ha.trans hab
      rcases (abs_eq_of_pos_or_neg ha.le).mp hx' with hX|hX <;>
        rcases (abs_eq_of_pos_or_neg hb.le).mp hy' with hY|hY
      · exact .inl ⟨by simpa [hX,hY] using e,.inl ⟨hX ▸ hx,hY ▸ hy⟩⟩
      · exact .inr ⟨by simpa [hX,hY] using e,.inl ⟨hX ▸ hx,hY ▸ hy⟩⟩
      · exact .inr ⟨by simpa [hX,hY] using e,.inr ⟨hX ▸ hx,hY ▸ hy⟩⟩
      · exact .inl ⟨by simpa [hX,hY] using e,.inr ⟨hX ▸ hx,hY ▸ hy⟩⟩
    change a=min |x| |y| at H₁
    change b=max |x| |y| at H₂
    rcases le_total |x| |y| with hxy|hxy
    · rw [min_eq_left hxy] at H₁
      rw [max_eq_right hxy] at H₂
      exact test x y hx hy H₁.symm H₂.symm H₃
    · rw [min_eq_right hxy] at H₁
      rw [max_eq_left hxy] at H₂
      exact test y x hy hx H₁.symm H₂.symm (H₃.trans (mul_comm _ _))
  · have hb := ha.trans hab
    rintro (⟨rfl,h|h⟩|⟨rfl,h|h⟩)
    · exact mem_signedHeights.mpr ⟨a,h.1,b,h.2,by simp [abs_of_pos ha,abs_of_pos hb,
        min_eq_left hab.le,max_eq_right hab.le]⟩
    · exact mem_signedHeights.mpr ⟨-a,h.1,-b,h.2,by simp [abs_of_pos ha,abs_of_pos hb,
        min_eq_left hab.le,max_eq_right hab.le]⟩
    · exact mem_signedHeights.mpr ⟨a,h.1,-b,h.2,by simp [abs_of_pos ha,abs_of_pos hb,
        min_eq_left hab.le,max_eq_right hab.le]⟩
    · exact mem_signedHeights.mpr ⟨-a,h.1,b,h.2,by simp [abs_of_pos ha,abs_of_pos hb,
        min_eq_left hab.le,max_eq_right hab.le]⟩

theorem signedHeights_levels {S : Finset ℚ} {a b c : ℚ}
    (h : (a,b,c)∈signedHeights S) :
    a≤b ∧ 0≤a ∧ (0<a→a∈positiveLevels S) ∧ (0<b→b∈positiveLevels S) := by
  obtain ⟨x,hx,y,hy,H⟩ := mem_signedHeights.mp h
  cases H
  have ax (h : 0 < |x|) : |x|∈positiveLevels S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,h⟩
  have ay (h : 0 < |y|) : |y|∈positiveLevels S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hy,rfl⟩,h⟩
  rcases le_total |x| |y| with e|e
  · rw [min_eq_left e,max_eq_right e]
    exact ⟨e,abs_nonneg x,ax,ay⟩
  · rw [min_eq_right e,max_eq_left e]
    exact ⟨e,abs_nonneg y,ay,ax⟩

noncomputable def baseSign (S : Finset ℚ) (p : ℚ×ℚ) : ℚ := by
  classical
  exact if sameSign S p.1 p.2 then p.1*p.2 else -(p.1*p.2)

theorem offdiag_count (S : Finset ℚ) :
    ((signedHeights S).filter fun w=>0<w.1 ∧ w.1<w.2.1).card =
      2*(positiveLevels S).card.choose 2 -(singleLevels S).card.choose 2 := by
  classical
  let P := increasingPairs (positiveLevels S)
  let U := increasingPairs (singleLevels S)
  let f := fun p : ℚ×ℚ => (p.1,p.2,baseSign S p)
  let g := fun p : ℚ×ℚ => (p.1,p.2,-baseSign S p)
  have uf : U⊆P := by
    intro p hp
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩,hlt⟩
  have fib (p : ℚ×ℚ) (hp : p∈P) : ∀ c : ℚ,
      (p.1,p.2,c)∈signedHeights S ↔ c=baseSign S p ∨ (p∉U ∧ c= -baseSign S p) := by
    obtain ⟨hh,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hh
    have pa := (level_mem.mp ha).1
    obtain ⟨hor,H⟩ := sign_options ha hb
    have EU : p∉U ↔ ¬(p.1∈singleLevels S∧p.2∈singleLevels S) := by
      simp [U,increasingPairs,hl]
    intro c
    rw [mem_off_iff pa hl,EU,←H]
    unfold baseSign
    by_cases hh : sameSign S p.1 p.2
    · rw [if_pos hh]
      tauto
    · rw [if_neg hh,neg_neg]
      tauto
  have e : ((signedHeights S).filter fun w=>0<w.1 ∧ w.1<w.2.1)=
      P.image f ∪ (P\U).image g := by
    ext w
    obtain ⟨a,b,c⟩ := w
    constructor
    · intro h
      obtain ⟨h,ha,hab⟩ := Finset.mem_filter.mp h
      obtain ⟨_,_,h₁,h₂⟩ := signedHeights_levels h
      have hp : (a,b)∈P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨h₁ ha,h₂ (ha.trans hab)⟩,hab⟩
      rcases (fib (a,b) hp c).mp h with e|⟨hu,e⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b),hp,by simpa [f] using e.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_sdiff.mpr
          ⟨hp,hu⟩,by simpa [g] using e.symm⟩)
    · intro h
      have prove (p : ℚ×ℚ) (hp : p∈P) (c : ℚ)
          (e : c=baseSign S p ∨ (p∉U ∧ c= -baseSign S p)) :
          (p.1,p.2,c)∈(signedHeights S).filter (fun w=>0<w.1 ∧ w.1<w.2.1) := by
        obtain ⟨hh,hl⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha,_⟩ := Finset.mem_product.mp hh
        exact Finset.mem_filter.mpr ⟨(fib p hp c).mpr e,(level_mem.mp ha).1,hl⟩
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
        rw [←he]
        exact prove p hp _ (.inl rfl)
      · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
        obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hp
        rw [←he]
        exact prove p hp _ (.inr ⟨hu,rfl⟩)
  have dis : Disjoint (P.image f) ((P\U).image g) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hg
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hw
    obtain ⟨q,_,he'⟩ := Finset.mem_image.mp hg
    have E := he.trans he'.symm
    have ep : p=q := Prod.ext (congrArg (fun x : ℚ×ℚ×ℚ=>x.1) E) (congrArg (fun x : ℚ×ℚ×ℚ=>x.2.1) E)
    subst q
    have hn : baseSign S p≠0 := by
      obtain ⟨hh,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hh
      have pn : p.1*p.2≠0 := (mul_pos (level_mem.mp ha).1 (level_mem.mp hb).1).ne'
      unfold baseSign
      split <;> simp [pn]
    have hh := congrArg (fun x : ℚ×ℚ×ℚ=>x.2.2) E
    exact hn (by change baseSign S p= -baseSign S p at hh; linarith)
  have fi : Function.Injective f := fun _ _ E =>
    Prod.ext (congrArg (fun x : ℚ×ℚ×ℚ=>x.1) E) (congrArg (fun x : ℚ×ℚ×ℚ=>x.2.1) E)
  have gi : Function.Injective g := fun _ _ E =>
    Prod.ext (congrArg (fun x : ℚ×ℚ×ℚ=>x.1) E) (congrArg (fun x : ℚ×ℚ×ℚ=>x.2.1) E)
  rw [e,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ fi,
    Finset.card_image_of_injective _ gi,Finset.card_sdiff_of_subset uf]
  have C : U.card≤P.card := Finset.card_le_card uf
  have hp : P.card=(positiveLevels S).card.choose 2 := Finset.card_product_filter_lt
  have hu : U.card=(singleLevels S).card.choose 2 := Finset.card_product_filter_lt
  omega

#print axioms offdiag_count
end OSP.Erdos660

namespace OSP.Erdos660

theorem zero_fiber {S : Finset ℚ} {b c : ℚ} (hb : 0<b) :
    (0,b,c)∈signedHeights S ↔ 0∈S ∧ b∈positiveLevels S ∧ c=0 := by
  constructor
  · intro h
    have hb' := (signedHeights_levels h).2.2.2 hb
    obtain ⟨x,hx,y,hy,H⟩ := mem_signedHeights.mp h
    have H₁ := congrArg Prod.fst H
    have H₃ := congrArg (fun p : ℚ×ℚ×ℚ=>p.2.2) H
    change 0=min |x| |y| at H₁
    change c=x*y at H₃
    rcases le_total |x| |y| with hxy|hxy
    · rw [min_eq_left hxy,eq_comm,abs_eq_zero] at H₁
      subst x
      exact ⟨hx,hb',by simpa using H₃⟩
    · rw [min_eq_right hxy,eq_comm,abs_eq_zero] at H₁
      subst y
      exact ⟨hy,hb',by simpa using H₃⟩
  · rintro ⟨h0,hS,rfl⟩
    rcases (level_mem.mp hS).2 with hh|hh
    · exact mem_signedHeights.mpr ⟨0,h0,b,hh,by simp [abs_of_pos hb,min_eq_left hb.le,max_eq_right hb.le]⟩
    · exact mem_signedHeights.mpr ⟨0,h0,-b,hh,by simp [abs_of_pos hb,min_eq_left hb.le,max_eq_right hb.le]⟩

theorem zero_count (S : Finset ℚ) :
    ((signedHeights S).filter fun w=>w.1=0 ∧ 0<w.2.1).card =
      if (0:ℚ)∈S then (positiveLevels S).card else 0 := by
  classical
  by_cases hh : (0:ℚ)∈S
  · rw [if_pos hh]
    let f : ℚ→ℚ×ℚ×ℚ := fun b=>(0,b,0)
    have E : (signedHeights S).filter (fun w=>w.1=0 ∧ 0<w.2.1)=
        (positiveLevels S).image f := by
      ext w
      obtain ⟨a,b,c⟩ := w
      constructor
      · rintro h
        obtain ⟨h,ha,hb⟩ := Finset.mem_filter.mp h
        change a=0 at ha
        subst a
        obtain ⟨_,hc,he⟩ := (zero_fiber hb).mp h
        subst c
        exact Finset.mem_image.mpr ⟨b,hc,rfl⟩
      · intro h
        obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
        rw [←he]
        have hp := (level_mem.mp hu).1
        exact Finset.mem_filter.mpr ⟨(zero_fiber hp).mpr ⟨hh,hu,rfl⟩,rfl,hp⟩
    rw [E,Finset.card_image_of_injective _ (fun _ _ H => congrArg (fun x : ℚ×ℚ×ℚ=>x.2.1) H)]
  · rw [if_neg hh]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    rintro ⟨a,b,c⟩ ha
    obtain ⟨h,haz,hb⟩ := Finset.mem_filter.mp ha
    change a=0 at haz
    subst a
    exact hh ((zero_fiber hb).mp h).1

theorem signedHeights_formula (S : Finset ℚ) :
    (signedHeights S).card =
      S.card + 2*(positiveLevels S).card.choose 2 - (singleLevels S).card.choose 2
        + (if (0:ℚ)∈S then (positiveLevels S).card else 0) := by
  classical
  let T := signedHeights S
  let D := T.filter fun w=>w.1=w.2.1
  let O := T.filter fun w=>0<w.1 ∧ w.1<w.2.1
  let Z := T.filter fun w=>w.1=0 ∧ 0<w.2.1
  have eq : T=D∪O∪Z := by
    ext w
    obtain ⟨a,b,c⟩ := w
    simp only [Finset.mem_union,Finset.mem_filter,D,O,Z]
    constructor
    · intro h
      obtain ⟨hab,ha,_,_⟩ := signedHeights_levels h
      rcases eq_or_lt_of_le hab with e|e
      · exact .inl (.inl ⟨h,e⟩)
      · rcases eq_or_lt_of_le ha with h0|h0
        · exact .inr ⟨h,h0.symm,by linarith only [h0,e]⟩
        · exact .inl (.inr ⟨h,h0,e⟩)
    · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h
  have hd : Disjoint D O := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw ho
    exact (Finset.mem_filter.mp ho).2.2.ne ((Finset.mem_filter.mp hw).2)
  have hz : Disjoint (D∪O) Z := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hZ
    obtain ⟨_,E,Hp⟩ := Finset.mem_filter.mp hZ
    rcases Finset.mem_union.mp hw with hD|hO
    · have He := (Finset.mem_filter.mp hD).2
      change w.1=w.2.1 at He
      linarith only [E,Hp,He]
    · have He := (Finset.mem_filter.mp hO).2.1
      linarith only [E,He]
  have Eq := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint hz,Finset.card_union_of_disjoint hd] at Eq
  change T.card=(D.card+O.card)+Z.card at Eq
  rw [Eq]
  unfold D O Z T
  rw [diagonal_count,offdiag_count,zero_count]
  have hsub : increasingPairs (singleLevels S) ⊆ increasingPairs (positiveLevels S) := by
    intro p hp
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩,hlt⟩
  have H := Finset.card_le_card hsub
  have hp : (increasingPairs (positiveLevels S)).card=(positiveLevels S).card.choose 2 := Finset.card_product_filter_lt
  have hu : (increasingPairs (singleLevels S)).card=(singleLevels S).card.choose 2 := Finset.card_product_filter_lt
  rw [hp,hu] at H
  omega

theorem arithmetic_keys_formula {ι : Type*} [Fintype ι] (R z : ι→ℚ)
    (hs : ∀ i,(R i)^2+(z i)^2=1) (hr : ∀ i,0<R i) (hzi : Function.Injective z) :
    let S := (Finset.univ : Finset ι).image z
    let a := (positiveLevels S).card
    let u := (singleLevels S).card
    let e := if (0:ℚ)∈S then a else 0
    (arithmeticKeys R z).card=Fintype.card ι+2*a.choose 2-u.choose 2+e := by
  dsimp only
  rw [key_card_signature R z hs hr,signedHeights_formula,
    Finset.card_image_of_injective _ hzi,Finset.card_univ]

#print axioms arithmetic_keys_formula
end OSP.Erdos660
