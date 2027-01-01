import CubeMobius
import CubeDegrees
import CutoffRec

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable

def rankWeight (r : ℕ) : ℕ→ℝ
  | 0=>1
  | k+1=>((r:ℝ)-1)^k

def cubeWeight (r n : ℕ) (x : Cube r n) : ℝ := rankWeight r (cubeRank x)
lemma rankWeight_pos {r:ℕ} (hr:2≤r) (k:ℕ) : 0<rankWeight r k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k =>
    rw [rankWeight]
    have h : (1:ℝ)<(r:ℝ) := by exact_mod_cast (show 1<r by omega)
    exact pow_pos (sub_pos.mpr h) _
lemma cubeWeight_pos {r n:ℕ} (hr:2≤r) (x:Cube r n) : 0<cubeWeight r n x := rankWeight_pos hr _

lemma cube_hmu (r n:ℕ) (x:Cube r n) :
    (botMu (cubeData r n) x:ℝ)=signed (fun _=>cubeWeight r n x) ((cubeData r n).ρ x) := by
  cases x using WithBot.recBotCoe with
  | bot => rw [botMu_bot]; simp [signed,cubeWeight,rankWeight]
  | coe f =>
    rw [actual_cubeColumn,cubeColumn_coe]
    push_cast
    rfl

lemma cube_total (r n k:ℕ) : total (cubeData r n) (cubeWeight r n) k=cubicalWeights (r:ℝ) n k := by
  change total (cubeData r n) (fun x=>rankWeight r ((cubeData r n).ρ x)) k=_
  rw [rank_total_constant]
  cases k with
  | zero => rw [cube_rank_card_bot]; simp [rankWeight,cubicalWeights]
  | succ k => rw [cube_rank_card]; push_cast; rfl
lemma cube_total_pos {r n:ℕ} (hr:2≤r) (k:ℕ) (hk:k≤(cubeData r n).R) :
    0<total (cubeData r n) (cubeWeight r n) k := by
  change 0<total (cubeData r n) (fun x=>rankWeight r ((cubeData r n).ρ x)) k
  rw [rank_total_constant]
  have hc : 0<((rankSet (cubeData r n) k).card:ℝ) := by
    exact_mod_cast (cube_rank_nonempty (show 0<r by omega) (show k≤n+1 from hk)).card_pos
  exact mul_pos hc (rankWeight_pos hr _)
lemma cube_couplings {r n:ℕ} (hr:2≤r) (i:ℕ) (hi:i<(cubeData r n).R) :
    ∃ κ,rankCoupling (cubeData r n) (cubeWeight r n) i κ := by
  exact biregular_coupling (cube_biregular (show 0<r by omega) hi)
    (cube_rank_nonempty (show 0<r by omega) hi.le)
    (cube_rank_nonempty (show 0<r by omega) hi) (rankWeight r) (rankWeight_pos hr i) (rankWeight_pos hr (i+1))

end Readdy
