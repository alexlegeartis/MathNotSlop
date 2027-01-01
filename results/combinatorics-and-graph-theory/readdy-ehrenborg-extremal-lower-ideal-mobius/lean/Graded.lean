import CubeFinal
import Butterfly

noncomputable section
open Finset
namespace Readdy

-- Verify that the actual order, not merely its edge distribution, has the
-- required rank function in the sense that all covers are consecutive ranks.
def CoverGraded {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P] (g : RankData P) : Prop :=
    ∀ a b : P, a ⋖ b → g.ρ b=g.ρ a+1

lemma cube_graded {r n:ℕ} (hr:0<r) : CoverGraded (cubeData r n) := by
  intro a b hab
  have hlt : cubeRank a<cubeRank b := cubeRank_strict hab.lt
  change cubeRank b=cubeRank a+1
  by_contra! hne
  have hgap : cubeRank a+1<cubeRank b := by omega
  cases a using WithBot.recBotCoe with
  | bot =>
    cases b using WithBot.recBotCoe with
    | bot => exact (lt_irrefl _ hab.lt)
    | coe g =>
      have hn : 0<starCount g := by simpa using hgap
      obtain ⟨i,hi⟩:=card_pos.mp (show 0<(stars g).card from hn)
      let p : (↥(stars g)) × Fin r := (⟨i,hi⟩,⟨0,hr⟩)
      have H:=lowerAt_ok g p
      have hla : (⊥ : Cube r n)<(lowerAt g p:Cube r n) := WithBot.bot_lt_coe _
      have hlb : (lowerAt g p:Cube r n)<(g:Cube r n) := WithBot.coe_lt_coe.mpr (lt_of_le_of_ne H.1 (fun he=>by rw [he] at H; omega))
      exact hab.2 hla hlb
  | coe f =>
    cases b using WithBot.recBotCoe with
    | bot => exact (not_lt_bot hab.lt).elim
    | coe g =>
      have hfg : f≤g := WithBot.coe_le_coe.mp hab.le
      have hgap' : starCount f+1<starCount g := by simp at hgap; omega
      have hs : (stars g \ stars f).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset (stars_mono hfg)]
        unfold starCount at hgap'; omega
      obtain ⟨i,hi⟩:=hs
      have hfi : f i≠Symbol.star := fun h=>(mem_sdiff.mp hi).2 ((mem_stars f _).mpr h)
      have hgi : g i=Symbol.star := (mem_stars g _).mp (mem_sdiff.mp hi).1
      let h := Function.update f i Symbol.star
      have H:=make_star f i hfi
      have hfg' : f<h := lt_of_le_of_ne H.1 (fun he=>by change f=Function.update f i Symbol.star at he; rw [←he] at H; omega)
      have hhg : h≤g := by
        intro j; change Function.update f i Symbol.star j≤g j
        by_cases he:j=i
        · subst j; rw [Function.update_self,hgi]
        · rw [Function.update_of_ne he]; exact hfg j
      have hhg' : h<g := lt_of_le_of_ne hhg (fun he=>by change Function.update f i Symbol.star=g at he; rw [he] at H; omega)
      exact hab.2 (WithBot.coe_lt_coe.mpr hfg') (WithBot.coe_lt_coe.mpr hhg')

namespace Fly
lemma intermediateCert : ∀ a b : Fin 18,leB a b=true → rk a+1<rk b →
    ∃ c : Fin 18,leB a c=true ∧ leB c b=true ∧ a≠c ∧ c≠b := by decide +kernel
lemma fly_graded : CoverGraded data := by
  intro a b hab
  have h := data.strict hab.lt
  by_contra! hn
  have hg : rk (code a)+1<rk (code b) := by change rk (code a)<rk (code b) at h; change rk (code b)≠rk (code a)+1 at hn; omega
  obtain ⟨c,ha,hb,hac,hcb⟩ := intermediateCert (code a) (code b) hab.le hg
  exact hab.2 (lt_of_le_of_ne (show a≤v c from ha) hac) (lt_of_le_of_ne (show v c≤b from hb) hcb)
end Fly
end Readdy
