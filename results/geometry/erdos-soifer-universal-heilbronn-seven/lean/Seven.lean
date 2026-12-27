import Sweep
import FanBound

open MeasureTheory Set
noncomputable section
namespace Soifer

open Sweep in
set_option maxHeartbeats 1400000 in
theorem seven {K : Set Pt} (H : Body K) (unit : volume K = 1) : Forces K (1/9) 7 := by
  intro p inj mem
  by_contra! fail
  have big : Large (1/9) p := by
    intro i j k hij hjk
    have h := fail i j k hij hjk
    unfold area at h; linarith
  obtain ⟨o,r,y,byd,h,signs⟩ := prepare H unit inj mem big
  let x : Fan.Data ℝ := ⟨
    scaled o (r 0) (r 1),
    scaled o (r 0) (r 2),
    scaled o (r 0) (r 3),
    scaled o (r 0) (r 4),
    scaled o (r 0) (r 5),
    scaled o (r 1) (r 2),
    scaled o (r 1) (r 3),
    scaled o (r 1) (r 4),
    scaled o (r 1) (r 5),
    scaled o (r 2) (r 3),
    scaled o (r 2) (r 4),
    scaled o (r 2) (r 5),
    scaled o (r 3) (r 4),
    scaled o (r 3) (r 5),
    scaled o (r 4) (r 5)⟩
  apply Fan.impossible (x := x)
  constructor
  all_goals dsimp only [x]
  · exact sub_pos.mpr (h 0 1 (by decide)).1
  · exact sub_pos.mpr (h 0 2 (by decide)).1
  · exact sub_pos.mpr (h 0 3 (by decide)).1
  · exact sub_pos.mpr (h 0 4 (by decide)).1
  · exact sub_pos.mpr (h 0 5 (by decide)).1
  · exact sub_pos.mpr (h 1 2 (by decide)).1
  · exact sub_pos.mpr (h 1 3 (by decide)).1
  · exact sub_pos.mpr (h 1 4 (by decide)).1
  · exact sub_pos.mpr (h 1 5 (by decide)).1
  · exact sub_pos.mpr (h 2 3 (by decide)).1
  · exact sub_pos.mpr (h 2 4 (by decide)).1
  · exact sub_pos.mpr (h 2 5 (by decide)).1
  · exact sub_pos.mpr (h 3 4 (by decide)).1
  · exact sub_pos.mpr (h 3 5 (by decide)).1
  · exact sub_pos.mpr (h 4 5 (by decide)).1
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 2 (by decide)).2, (h 2 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 3 (by decide)).2, (h 3 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 2 (by decide)).2, (h 2 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 3 (by decide)).2, (h 3 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 2 (by decide)).2, (h 2 3 (by decide)).2, (h 3 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 2 (by decide)).2, (h 2 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 3 (by decide)).2, (h 3 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 2 (by decide)).2, (h 2 3 (by decide)).2, (h 3 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 2 (by decide)).2, (h 2 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 3 (by decide)).2, (h 3 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 2 (by decide)).2, (h 2 3 (by decide)).2, (h 3 4 (by decide)).2, (h 4 5 (by decide)).2]
  · linarith only [(byd 0).1,(byd 5).2,
      (h 0 1 (by decide)).2, (h 1 2 (by decide)).2, (h 2 3 (by decide)).2, (h 3 4 (by decide)).2, (h 4 5 (by decide)).2]
  · exact plucker o (r 0) (r 1) (r 2) (r 3)
  · exact plucker o (r 0) (r 1) (r 2) (r 4)
  · exact plucker o (r 0) (r 1) (r 2) (r 5)
  · exact plucker o (r 0) (r 1) (r 3) (r 4)
  · exact plucker o (r 0) (r 1) (r 3) (r 5)
  · exact plucker o (r 0) (r 1) (r 4) (r 5)
  · exact plucker o (r 0) (r 2) (r 3) (r 4)
  · exact plucker o (r 0) (r 2) (r 3) (r 5)
  · exact plucker o (r 0) (r 2) (r 4) (r 5)
  · exact plucker o (r 0) (r 3) (r 4) (r 5)
  · exact plucker o (r 1) (r 2) (r 3) (r 4)
  · exact plucker o (r 1) (r 2) (r 3) (r 5)
  · exact plucker o (r 1) (r 2) (r 4) (r 5)
  · exact plucker o (r 1) (r 3) (r 4) (r 5)
  · exact plucker o (r 2) (r 3) (r 4) (r 5)
  · exact signs 0 1 2 (by decide) (by decide)
  · exact signs 1 2 3 (by decide) (by decide)
  · exact signs 2 3 4 (by decide) (by decide)
  · exact signs 3 4 5 (by decide) (by decide)
  · exact signs 0 1 3 (by decide) (by decide)
  · exact signs 0 2 3 (by decide) (by decide)
  · exact signs 1 2 4 (by decide) (by decide)
  · exact signs 1 3 4 (by decide) (by decide)
  · exact signs 2 3 5 (by decide) (by decide)
  · exact signs 2 4 5 (by decide) (by decide)
  · exact signs 0 1 4 (by decide) (by decide)
  · exact signs 0 2 4 (by decide) (by decide)
  · exact signs 0 3 4 (by decide) (by decide)
  · exact signs 1 2 5 (by decide) (by decide)
  · exact signs 1 3 5 (by decide) (by decide)
  · exact signs 1 4 5 (by decide) (by decide)
  · exact signs 0 1 5 (by decide) (by decide)
  · exact signs 0 2 5 (by decide) (by decide)
  · exact signs 0 3 5 (by decide) (by decide)
  · exact signs 0 4 5 (by decide) (by decide)

end Soifer
