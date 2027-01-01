import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
open Set
namespace Sakata
theorem exchange {r Λ : ℝ} {S L : ℝ → ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hΛ : 0 < Λ) (hS : Continuous S) (hL : Continuous L)
    (gap : ∀ t ∈ Icc 0 Λ, ∀ s ∈ Icc (r/3) (2*r/3),
      t*S s+L s < max (t*S (r/6)+L (r/6)) (t*S (5*r/6)+L (5*r/6)))
    (left0 : ∀ s ∈ Icc 0 (r/3), L s < L r)
    (rightΛ : ∀ s ∈ Icc (2*r/3) 1, Λ*S s+L s < Λ*S (r/6)+L (r/6)) :
    ∃ t ∈ Ioo 0 Λ, ∃ a ∈ Icc 0 (r/3), ∃ b ∈ Icc (2*r/3) 1, a ≠ b ∧
      (∀ s ∈ Icc (0:ℝ) 1, t*S s+L s ≤ t*S a+L a) ∧
      (∀ s ∈ Icc (0:ℝ) 1, t*S s+L s ≤ t*S b+L b) := by
  let F := fun t s : ℝ => t*S s + L s
  let G : Set (ℝ × ℝ) := {p | ∀ s ∈ Icc (0:ℝ) 1, F p.1 s ≤ F p.1 p.2}
  have cg : IsClosed G := by
    simp only [G,setOf_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le ?_ ?_
    · exact (continuous_fst.mul continuous_const).add continuous_const
    · exact (continuous_fst.mul (hS.comp continuous_snd)).add (hL.comp continuous_snd)
  let W := fun a b : ℝ => Prod.fst '' (((Icc 0 Λ) ×ˢ (Icc a b)) ∩ G)
  have cl (a b : ℝ) : IsClosed (W a b) :=
    (((isCompact_Icc.prod isCompact_Icc).inter_right cg).image continuous_fst).isClosed
  have mid : r/6 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have cover : Icc 0 Λ ⊆ W (2*r/3) 1 ∪ W 0 (r/3) := by
    intro t ht
    have c : Continuous (F t) := (continuous_const.mul hS).add hL
    obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMaxOn ⟨_,mid⟩ c.continuousOn
    have g : (t,s) ∈ G := fun _ hu => h hu
    by_cases hi : 2*r/3 ≤ s
    · exact Or.inl ⟨(t,s),⟨⟨ht,hi,hs.2⟩,g⟩,rfl⟩
    by_cases lo : s ≤ r/3
    · exact Or.inr ⟨(t,s),⟨⟨ht,hs.1,lo⟩,g⟩,rfl⟩
    have m : 5*r/6 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    exact False.elim ((not_lt_of_ge (max_le (h mid) (h m)))
      (gap t ht s ⟨le_of_not_ge lo,le_of_not_ge hi⟩))
  have noL : 0 ∉ W 0 (r/3) := by
    rintro ⟨⟨t,s⟩,⟨⟨_,hs⟩,h⟩,e⟩
    change t = 0 at e
    subst t
    have l : L r ≤ L s := by
      simpa [F] using (show F 0 r ≤ F 0 s from h r ⟨hr.le,hr1.le⟩)
    exact (left0 s hs).not_ge l
  have noR : Λ ∉ W (2*r/3) 1 := by
    rintro ⟨⟨t,s⟩,⟨⟨_,hs⟩,h⟩,e⟩
    change t = Λ at e
    subst t
    exact (rightΛ s hs).not_ge (h _ mid)
  have h0 : 0 ∈ Icc 0 Λ := ⟨le_rfl,hΛ.le⟩
  have h1 : Λ ∈ Icc 0 Λ := ⟨hΛ.le,le_rfl⟩
  obtain ⟨t,ht,hb,ha⟩ := isPreconnected_Icc_aux 0 Λ _ _ hΛ.le (cl _ _) (cl _ _)
    cover ⟨h0,(cover h0).resolve_right noL⟩ ⟨h1,(cover h1).resolve_left noR⟩
  have hpos := lt_of_le_of_ne ht.1 (fun e => noL (e.symm ▸ ha))
  have hlt := lt_of_le_of_ne ht.2 (fun e => noR (e ▸ hb))
  obtain ⟨⟨u,a⟩,⟨⟨_,aa⟩,ga⟩,ea⟩ := ha
  obtain ⟨⟨v,b⟩,⟨⟨_,bb⟩,gb⟩,eb⟩ := hb
  change u = t at ea
  change v = t at eb
  subst u; subst v
  exact ⟨t,⟨hpos,hlt⟩,a,aa,b,bb,ne_of_lt (by linarith [aa.2,bb.1]),ga,gb⟩
end Sakata
