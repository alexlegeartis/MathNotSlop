import Statements
import GroundTransport
open Finset
namespace Trace
variable {m n k c d : ℕ}
lemma straightImage_inj (h : n≤m) :
    Function.Injective (straightImage (k:=k) (c:=c) (d:=d) h) :=
  Finset.map_injective (straightEquiv h).toEmbedding
theorem problem12_straight (L : Lovasz) (hm : n<m) (hk : k≤n)
    (hcd : d<c) (hck : c<k) (hc : c+d=n) (S : Finset (StraightAvailable m n k c d)) :
    let s:=m-n
    let a:=k-c
    let b:=k-d
    (s<a+b → (StraightMax S ↔ S=univ) ∧ (StraightMax S → S.card=n.choose d*(s.choose a+s.choose b))) ∧
    (s=a+b → (StraightMax S ↔ StraightPairPick S) ∧ (StraightMax S → S.card=n.choose d*s.choose b)) ∧
    (a+b<s → s<2*b →
      (StraightMax S ↔ S=univ.filter (fun w : StraightAvailable m n k c d => (w.val∩firstBlock m n).card=d)) ∧
      (StraightMax S → S.card=n.choose d*s.choose b)) ∧
    (2*b≤s →
      (StraightMax S ↔
        (myFormula n d s a b≤mxFormula n d s a b ∧ ∃ i : Fin n,
          S=univ.filter (fun w : StraightAvailable m n k c d => groundRelabel hm.le (Sum.inl i)∈w.val)) ∨
        (mxFormula n d s a b≤myFormula n d s a b ∧ ∃ j : Fin s,
          S=univ.filter (fun w : StraightAvailable m n k c d => groundRelabel hm.le (Sum.inr j)∈w.val))) ∧
      (StraightMax S → (S.card:ℝ)=max (mxFormula n d s a b) (myFormula n d s a b))) := by
  dsimp only
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv hm.le
  let T := S.map e.symm.toEmbedding
  have E : straightImage hm.le T=S := by ext w; simp [straightImage,T,e]
  have F := complementary_classification L (show 0<m-n by omega) hk hcd hck hc T
  have M := straight_max hm.le T
  rw [E] at M
  have C : S.card=T.card := by rw [← E,straight_card]
  refine ⟨?_,?_,?_,?_⟩
  · intro hs
    obtain ⟨F1,F2⟩ := F.1 hs
    refine ⟨?_,fun h => by rw [C]; exact F2 (M.mp h)⟩
    constructor
    · intro h; rw [← E,F1.mp (M.mp h),straight_tot]
    · intro h
      apply M.mpr (F1.mpr (straightImage_inj hm.le ?_))
      rw [E,h,straight_tot]
  · intro hs
    obtain ⟨F1,F2⟩ := F.2.1 hs
    have H := straight_pair hm.le T
    rw [E] at H
    exact ⟨M.trans (F1.trans H.symm),fun h => by rw [C]; exact F2 (M.mp h)⟩
  · intro hs hu
    obtain ⟨F1,F2⟩ := F.2.2.1 hs hu
    refine ⟨?_,fun h => by rw [C]; exact F2 (M.mp h)⟩
    constructor
    · intro h; rw [← E,F1.mp (M.mp h),straight_low]
    · intro h
      apply M.mpr (F1.mpr (straightImage_inj hm.le ?_))
      rw [E,h,straight_low]
  · intro hs
    obtain ⟨F1,F2⟩ := F.2.2.2 hs
    refine ⟨?_,fun h => by rw [C]; exact F2 (M.mp h)⟩
    constructor
    · intro h
      rcases F1.mp (M.mp h) with ⟨h,i,hi⟩|⟨h,j,hj⟩
      · exact Or.inl ⟨h,⟨i,by rw [← E,hi,straight_star]⟩⟩
      · exact Or.inr ⟨h,⟨j,by rw [← E,hj,straight_star]⟩⟩
    · rintro (⟨h,i,hi⟩|⟨h,j,hj⟩)
      · apply M.mpr (F1.mpr (Or.inl ⟨h,⟨i,straightImage_inj hm.le ?_⟩⟩))
        rw [E,hi,straight_star]
      · apply M.mpr (F1.mpr (Or.inr ⟨h,⟨j,straightImage_inj hm.le ?_⟩⟩))
        rw [E,hj,straight_star]
end Trace
