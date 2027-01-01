import Sharpness
open Set Metric Filter Topology
open scoped ENNReal NNReal
namespace BRZ

/-- Banakh–Repovš–Zarichnyi (2009), Problem 1.9: the distortion bound is the
literal product of the extended Lipschitz ratio suprema. All other assumptions
are exactly the source assumptions (injectivity is enough in place of embedding). -/
theorem problem_1_9 {X:Type*} [MetricSpace X] [LocallyConnectedSpace X]
    (hgp:FourPointGP1 X) (f:UnitInterval→X)
    (hinj:Function.Injective f) (h:distortion f<2) : IsOpenEmbedding f :=
  open_embedding f (gp1_iff_fourPoint.mpr hgp) hinj h

/-- The prior Example 1.11, with the horizontal interior reparameterized to
(0,1). The bound is sharp even in the stronger NP₁ class. -/
theorem optimal_threshold : NP1 Triode ∧ GP1 Triode ∧ LocallyConnectedSpace Triode ∧
    ∃ f:UnitInterval→Triode, IsEmbedding f ∧ distortion f=2 ∧ ¬ IsOpenEmbedding f := by
  refine ⟨triode_NP,triode_GP,triode_locallyConnected,horizontal,horizontal_embedding,horizontal_distortion,?_⟩
  intro ho
  exact horizontal_notOpen ho.isOpenMap.isOpen_range

#print axioms gp1_iff_fourPoint
#print axioms span_ge_two
#print axioms nearest_pair
#print axioms open_subarc
#print axioms control_of_distortion
#print axioms problem_1_9
#print axioms rayNP
#print axioms triode_NP
#print axioms triode_locallyConnected
#print axioms horizontal_distortion
#print axioms horizontal_notOpen
#print axioms optimal_threshold
#check problem_1_9
#check optimal_threshold

end BRZ
