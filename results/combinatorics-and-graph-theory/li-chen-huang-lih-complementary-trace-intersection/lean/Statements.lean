import ActualBoundary
open Finset
namespace Trace
variable {n d s a b k c : ℕ}
noncomputable def mxFormula (n d s a b : ℕ) : ℝ :=
  (n.choose d:ℝ)*(((n-d:ℕ):ℝ)/n*s.choose a+(d:ℝ)/n*s.choose b)
noncomputable def myFormula (n d s a b : ℕ) : ℝ :=
  (n.choose d:ℝ)*((a:ℝ)/s*s.choose a+(b:ℝ)/s*s.choose b)
lemma small_size (F : Family n d s a b) (h : F=(fun _=>univ,fun _=>univ)) :
    size F = n.choose d*(s.choose a+s.choose b) := by
  rw [h]; simp [size,layer_card]
lemma actual_small (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n) (hab : a<b)
    (hs : s<a+b) (S : Finset (Available n s k c d)) :
    (ActualMax S ↔ S=univ) ∧ (ActualMax S → S.card=n.choose d*(s.choose a+s.choose b)) := by
  let F := lower hc hca hdb hdc S
  have E := lift_lower hc hca hdb hdc S
  change lift hc hca hdb hdc F=S at E
  have hm := lift_max hc hca hdb hdc F
  have hsmall := small_class hs hab F
  rw [E] at hm
  have eql : F=(fun _=>univ,fun _=>univ) ↔ S=univ := by
    constructor
    · intro h; rw [← E,h,lift_all]
    · intro h
      rw [← lower_lift hc hca hdb hdc (fun _=>univ,fun _=>univ),lift_all]
      rw [← h]
  refine ⟨hm.trans (hsmall.trans eql),fun h => ?_⟩
  have he := hsmall.mp (hm.mp h)
  rw [← E,lift_card]
  exact small_size F he
lemma actual_boundary (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n) (hab : a<b)
    (hs : s=a+b) (S : Finset (Available n s k c d)) :
    (ActualMax S ↔ ActualPairPick S) ∧ (ActualMax S → S.card=n.choose d*s.choose b) := by
  let F := lower hc hca hdb hdc S
  have E : lift hc hca hdb hdc F=S := lift_lower hc hca hdb hdc S
  have hm := lift_max hc hca hdb hdc F
  have hb := boundary_class hs hab F
  have hp := literal_pairPick hc hca hdb hdc hs F
  rw [E] at hm hp
  refine ⟨hm.trans (hb.trans ((pairPick_iff hs F).symm.trans hp.symm)),fun h => ?_⟩
  have C := max_complete (hm.mp h)
  rw [← E,lift_card,C,boundary_complete_size hs,layer_card,layer_card]
lemma actual_middle (L : Lovasz) (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (ha : 0<a) (hab : a+b<s) (hs : s<2*b) (S : Finset (Available n s k c d)) :
    (ActualMax S ↔ S=univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d)) ∧
    (ActualMax S → S.card=n.choose d*s.choose b) := by
  let F := lower hc hca hdb hdc S
  have E : lift hc hca hdb hdc F=S := lift_lower hc hca hdb hdc S
  have hm := lift_max hc hca hdb hdc F
  have hmid := middle_class L ha hab hs F
  rw [E] at hm
  have eql : F=allLow ↔ S=univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d) := by
    constructor
    · intro h; rw [← E,h,lift_low]
    · intro h
      rw [← lower_lift hc hca hdb hdc (allLow : Family n d s a b),lift_low,← h]
  refine ⟨hm.trans (hmid.trans eql),fun h => ?_⟩
  have he := hmid.mp (hm.mp h)
  rw [← E,lift_card,he,allLow_size,layer_card,layer_card]
lemma actual_large (L : Lovasz) (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n)
    (hd : 0<d) (ha : 0<a) (hab : a<b) (hs : 2*b≤s) (S : Finset (Available n s k c d)) :
    (ActualMax S ↔
      (myFormula n d s a b≤mxFormula n d s a b ∧ ∃ i : Fin n,S=actualStar (Sum.inl i)) ∨
      (mxFormula n d s a b≤myFormula n d s a b ∧ ∃ j : Fin s,S=actualStar (Sum.inr j))) ∧
    (ActualMax S → (S.card:ℝ)=max (mxFormula n d s a b) (myFormula n d s a b)) := by
  let F := lower hc hca hdb hdc S
  have E : lift hc hca hdb hdc F=S := lift_lower hc hca hdb hdc S
  have hm := lift_max hc hca hdb hdc F
  rw [E] at hm
  have hM := large_class L hd hdc ha hab hs F
  have Hx : MX n d s a b=mxFormula n d s a b := by rw [MX_formula hd (by omega),N,layer_card]; rfl
  have Hy : MY n d s a b=myFormula n d s a b := by rw [MY_formula ha (by omega) (by omega) (by omega),N,layer_card]; rfl
  constructor
  · constructor
    · intro h
      rcases hM.mp (hm.mp h) with ⟨hh,i,hi⟩|⟨hh,j,hj⟩
      · exact Or.inl ⟨by rwa [← Hx,← Hy],⟨i,by rw [← E,hi,lift_inStar]⟩⟩
      · exact Or.inr ⟨by rwa [← Hx,← Hy],⟨j,by rw [← E,hj,lift_outStar]⟩⟩
    · rintro (⟨hh,i,hi⟩|⟨hh,j,hj⟩)
      · apply hm.mpr (hM.mpr (Or.inl ⟨by rwa [Hx,Hy],⟨i,?_⟩⟩))
        rw [← lower_lift hc hca hdb hdc (inStar i : Family n d s a b),lift_inStar,← hi]
      · apply hm.mpr (hM.mpr (Or.inr ⟨by rwa [Hx,Hy],⟨j,?_⟩⟩))
        rw [← lower_lift hc hca hdb hdc (outStar j : Family n d s a b),lift_outStar,← hj]
  · intro h
    rcases hM.mp (hm.mp h) with ⟨hh,i,hi⟩|⟨hh,j,hj⟩
    · rw [← E,lift_card,hi,inStar_size hd hdc (by omega),← Hx,← Hy,max_eq_left hh]
    · rw [← E,lift_card,hj,outStar_size ha (by omega) hs hab,← Hx,← Hy,max_eq_right hh]
-- The stronger domain explicitly noted in the pinned proof.md: n < 2k-3 is unnecessary.
-- Ground block sizes n and s=m−n; a,b as in the paper.
theorem complementary_classification (L : Lovasz) (hm : 0<s) (hk : k≤n)
    (hcd : d<c) (hck : c<k) (hc : c+d=n) (S : Finset (Available n s k c d)) :
    let a:=k-c
    let b:=k-d
    (s<a+b → (ActualMax S ↔ S=univ) ∧ (ActualMax S → S.card=n.choose d*(s.choose a+s.choose b))) ∧
    (s=a+b → (ActualMax S ↔ ActualPairPick S) ∧ (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (a+b<s → s<2*b →
      (ActualMax S ↔ S=univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d)) ∧
      (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (2*b≤s →
      (ActualMax S ↔
        (myFormula n d s a b≤mxFormula n d s a b ∧ ∃ i : Fin n,S=actualStar (Sum.inl i)) ∨
        (mxFormula n d s a b≤myFormula n d s a b ∧ ∃ j : Fin s,S=actualStar (Sum.inr j))) ∧
      (ActualMax S → (S.card:ℝ)=max (mxFormula n d s a b) (myFormula n d s a b))) := by
  dsimp only
  have hca : c+(k-c)=k := by omega
  have hdb : d+(k-d)=k := by omega
  have hdc : 2*d<n := by omega
  have hd : 0<d := by omega
  have ha : 0<k-c := by omega
  have hab : k-c<k-d := by omega
  exact ⟨fun hs => actual_small hc hca hdb hdc hab hs S,
    fun hs => actual_boundary hc hca hdb hdc hab hs S,
    fun hs hu => actual_middle L hc hca hdb hdc ha hs hu S,
    fun hs => actual_large L hc hca hdb hdc hd ha hab hs S⟩
-- Original source range is an immediate restriction of the stronger result.
theorem problem12 (L : Lovasz) (hm : 0<s) (hk : k≤n) (hn : n<2*k-3)
    (hcd : d<c) (hck : c<k) (hc : c+d=n) (S : Finset (Available n s k c d)) :
    let a:=k-c
    let b:=k-d
    (s<a+b → (ActualMax S ↔ S=univ) ∧ (ActualMax S → S.card=n.choose d*(s.choose a+s.choose b))) ∧
    (s=a+b → (ActualMax S ↔ ActualPairPick S) ∧ (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (a+b<s → s<2*b →
      (ActualMax S ↔ S=univ.filter (fun w : Available n s k c d => w.val.toLeft.card=d)) ∧
      (ActualMax S → S.card=n.choose d*s.choose b)) ∧
    (2*b≤s →
      (ActualMax S ↔
        (myFormula n d s a b≤mxFormula n d s a b ∧ ∃ i : Fin n,S=actualStar (Sum.inl i)) ∨
        (mxFormula n d s a b≤myFormula n d s a b ∧ ∃ j : Fin s,S=actualStar (Sum.inr j))) ∧
      (ActualMax S → (S.card:ℝ)=max (mxFormula n d s a b) (myFormula n d s a b))) :=
  complementary_classification L hm hk hcd hck hc S
end Trace
