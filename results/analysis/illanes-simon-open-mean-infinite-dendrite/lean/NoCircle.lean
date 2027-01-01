import Cuts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

lemma no_circle (f : Circle → D) (hf : Continuous f) : ¬ Function.Injective f := by
  intro hi
  have H₀ : (1:Circle)≠-1 := by exact (Circle.neg_ne_self (1:Circle)).symm
  obtain ⟨z,H⟩ := separates_distinct (f 1) (f (-1)) (hi.ne H₀)
  have cut {x y : Circle} (ha : f x∈above z) (hb : f y∈outside z) : False := by
    have Hax : f x≠z := by
      intro h; rw [h] at ha
      exact (lt_irrefl _) ha.2
    have Hby : f y≠z := by
      intro h; rw [h] at hb
      change meetD z z<height z at hb
      have hm : meetD z z=height z := by simp [meetD]
      linarith
    by_cases hz : z∈range f
    · obtain ⟨p,hp⟩ := hz
      have hx : x∈({p} : Set Circle)ᶜ := by
        intro h; exact Hax ((congrArg f (mem_singleton_iff.mp h)).trans hp)
      have hy : y∈({p} : Set Circle)ᶜ := by
        intro h; exact Hby ((congrArg f (mem_singleton_iff.mp h)).trans hp)
      have hS := (Circle.isPathConnected_compl_singleton p).isConnected.isPreconnected.image f hf.continuousOn
      obtain ⟨w,hw,he⟩ := cut_mem hS (mem_image_of_mem f hx) (mem_image_of_mem f hy) ha hb
      exact hw (mem_singleton_iff.mpr (hi (he.trans hp.symm)))
    · have hS := isPreconnected_univ.image f hf.continuousOn
      obtain ⟨w,_,he⟩ := cut_mem hS (mem_image_of_mem f (mem_univ x))
        (mem_image_of_mem f (mem_univ y)) ha hb
      exact hz ⟨w,he⟩
  rcases H with ⟨ha,hb⟩|⟨ha,hb⟩ <;> exact cut ha hb

#print axioms no_circle
end
end ISMean
