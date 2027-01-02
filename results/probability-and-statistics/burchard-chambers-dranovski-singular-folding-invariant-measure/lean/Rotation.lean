import Currents
import JordanMap
import DenseUnique

noncomputable section
open Function Set MeasureTheory
namespace BCD

theorem T_embedding (b : C) : MeasurableEmbedding (T b) := by
  rw [← R_comp b]; exact (R_embedding b).comp (R_embedding 0)

theorem rotation_rigidity : RotationRigidity := by
  intro b hb ν hν hmass
  apply FoldDK.signed_uniq (T_embedding b) _ ν hν hmass
  exact FoldDK.dense_unique (dense_rotation b hb)
end BCD
