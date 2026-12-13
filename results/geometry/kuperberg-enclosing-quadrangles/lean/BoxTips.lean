import ParallelQuad
import Strips
import Budget

namespace OSP.Kuperberg
open MeasureTheory Set KuperbergQuadrilateral

theorem normalized_box_tips {K : Set XY} (hc : IsCompact K)
    (hbox : unitSquare ⊆ K) (hcross : ∀ p ∈ K, |p.1|≤1 ∨ |p.2|≤1) :
    ∃ l r b t E W N S : ℝ,
      1≤l ∧ 1≤r ∧ 1≤b ∧ 1≤t ∧
      |E|≤1 ∧ |W|≤1 ∧ |N|≤1 ∧ |S|≤1 ∧
      ((r,E):XY)∈K ∧ ((-l,W):XY)∈K ∧ ((N,t):XY)∈K ∧ ((S,-b):XY)∈K ∧
      (∀ p∈K, -l≤p.1 ∧ p.1≤r ∧ -b≤p.2 ∧ p.2≤t) := by
  have sq1 : ((1,1):XY) ∈ K := hbox (by norm_num [unitSquare])
  have sq2 : ((-1,-1):XY) ∈ K := hbox (by norm_num [unitSquare])
  have ne : K.Nonempty := ⟨_,sq1⟩
  obtain ⟨P,hP,hPr⟩ := hc.exists_isMaxOn ne (continuous_fst : Continuous (Prod.fst : XY→ℝ)).continuousOn
  obtain ⟨Q,hQ,hQr⟩ := hc.exists_isMinOn ne (continuous_fst : Continuous (Prod.fst : XY→ℝ)).continuousOn
  obtain ⟨R,hR,hRr⟩ := hc.exists_isMaxOn ne (continuous_snd : Continuous (Prod.snd : XY→ℝ)).continuousOn
  obtain ⟨T,hT,hTr⟩ := hc.exists_isMinOn ne (continuous_snd : Continuous (Prod.snd : XY→ℝ)).continuousOn
  have a : 1≤P.1 := hPr sq1
  have b : Q.1≤ -1 := hQr sq2
  have c : 1≤R.2 := hRr sq1
  have d : T.2≤ -1 := hTr sq2
  let E := if P.1=1 then 1 else P.2
  let W := if Q.1= -1 then -1 else Q.2
  let N := if R.2=1 then 1 else R.1
  let S := if T.2= -1 then -1 else T.1
  refine ⟨-Q.1,P.1,-T.2,R.2,E,W,N,S,by linarith,a,by linarith,c,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [E]; split_ifs with h
    · norm_num
    · exact (hcross P hP).resolve_left (by rw [abs_of_nonneg (by linarith)]; exact not_le.mpr (lt_of_le_of_ne a (Ne.symm h)))
  · dsimp [W]; split_ifs with h
    · norm_num
    · exact (hcross Q hQ).resolve_left (by rw [abs_of_nonpos (by linarith)]; linarith [lt_of_le_of_ne b h])
  · dsimp [N]; split_ifs with h
    · norm_num
    · exact (hcross R hR).resolve_right (by rw [abs_of_nonneg (by linarith)]; exact not_le.mpr (lt_of_le_of_ne c (Ne.symm h)))
  · dsimp [S]; split_ifs with h
    · norm_num
    · exact (hcross T hT).resolve_right (by rw [abs_of_nonpos (by linarith)]; linarith [lt_of_le_of_ne d h])
  · dsimp [E]; split_ifs with h
    · rwa [h]
    · simpa only [Prod.mk.eta] using hP
  · simp only [neg_neg]; dsimp [W]; split_ifs with h
    · rwa [h]
    · simpa only [Prod.mk.eta] using hQ
  · dsimp [N]; split_ifs with h
    · rwa [h]
    · simpa only [Prod.mk.eta] using hR
  · simp only [neg_neg]; dsimp [S]; split_ifs with h
    · rwa [h]
    · simpa only [Prod.mk.eta] using hT
  · intro p hp
    rw [neg_neg,neg_neg]
    exact ⟨hQr hp,hPr hp,hTr hp,hRr hp⟩

#print axioms normalized_box_tips
end OSP.Kuperberg
