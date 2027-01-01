import Realize
namespace CompactChain
noncomputable section
variable (e : Data ↪ ℕ)
def truncState (L : ℕ) (s : State) : State := (s.1,trunc L s.2)
theorem trunc_pair_cont (L : ℕ) (f : State → State → ℝ) :
    Continuous (fun z : Space e × Space e =>
      f (truncState L ((realizeEquiv e).symm z.1))
        (truncState L ((realizeEquiv e).symm z.2))) := by
  letI : TopologicalSpace Color := ⊥
  letI : DiscreteTopology Color := ⟨rfl⟩
  letI : TopologicalSpace (Option Data) := ⊥
  letI : DiscreteTopology (Option Data) := ⟨rfl⟩
  have hc : Continuous (paletteEquiv.symm : Palette → Color) := continuous_of_discreteTopology
  have ht : Continuous (fun x : Space e => truncState L ((realizeEquiv e).symm x)) :=
    (hc.comp continuous_fst).prodMk ((trunc_cont e L id).comp continuous_snd)
  have hf : Continuous (fun p : State × State => f p.1 p.2) := continuous_of_discreteTopology
  exact hf.comp ((ht.comp continuous_fst).prodMk (ht.comp continuous_snd))
end
end CompactChain
