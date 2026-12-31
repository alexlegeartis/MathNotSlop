import Ball
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def ballLinear (f : K H) : H→ₗ[ℂ]ℂ where
  toFun := f.val
  map_add' := ball_add f
  map_smul' := ball_smul f
theorem ballContinuous (f : K H) : Continuous f.val :=
  (ballLinear f).mkContinuous 1 (fun x => by change ‖f.val x‖≤1*‖x‖; simpa using ball_bound f x) |>.continuous
def restriction [SeparableSpace H] (f : K H) : ℕ→ℂ := fun n => f.val (denseSeq H n)
theorem restriction_cont [SeparableSpace H] : Continuous (restriction (H:=H)) :=
  continuous_pi fun n => (continuous_apply _).comp continuous_subtype_val
theorem restriction_inj [SeparableSpace H] : Function.Injective (restriction (H:=H)) := by
  intro f g h
  apply Subtype.ext
  funext x
  exact (denseRange_denseSeq H).induction_on (p:=fun x => f.val x=g.val x) x
    (isClosed_eq (ballContinuous f) (ballContinuous g)) (fun n => congrFun h n)
instance [SeparableSpace H] : MetrizableSpace (K H) :=
  (restriction_cont.isClosedEmbedding restriction_inj).isEmbedding.metrizableSpace
instance [SeparableSpace H] : SecondCountableTopology (K H) :=
  (restriction_cont.isClosedEmbedding restriction_inj).isEmbedding.secondCountableTopology
end
end Beckhoff
