import Wicket.Frame

/-! The two unpaired edge pieces recover the placement uniquely. -/
namespace Wicket

namespace Middle

def frame (x : Middle) : Frame :=
  ⟨x.l.edge, x.r.edge, flag x.l.v, flag x.r.v, x.path⟩

def A (x : Middle) := east x.l.free + 1
def B (x : Middle) := north x.l.edge + x.l.packets.length + 1 + (flag x.l.v).toNat

theorem time (x : Middle) : x.A + x.B = x.frame.p.length + 1 := by
  have h := coordinates x.l.edge
  rw [edge_east] at h
  simp only [frame, A, B]
  omega

@[simp] theorem start (x : Middle) : x.frame.start x.A = x.l.packets.length := by
  simp [Frame.start, frame, A, edge_east]; omega

@[simp] theorem stop (x : Middle) : x.frame.stop x.A = x.r.packets.length := by
  rw [Frame.stop, start]
  exact ((runs_finish ..).mp x.ok).2

def toPlacement (x : Middle) : Placement where
  o := x.frame.outer
  i := x.frame.inner
  A := x.A
  B := x.B
  left := Nat.succ_pos _
  bottom := by unfold B; omega
  top := by
    rw [Frame.top_iff _ _ _ x.time, x.stop]
    simp only [frame, edge_east]
    omega
  gap := by
    rw [Frame.gap_iff _ _ _ x.time, x.start, x.stop]
    exact x.ok

theorem weight (x : Middle) : x.toPlacement.toRows.half = x.size := by
  simp only [Wicketed.half, Placement.toRows, toPlacement, half_diagram, border, Frame.inner,
    Frame.outer, frame, List.length_append, List.length_cons, List.length_nil, List.length_map,
    edge_length, dual_length, size]
  omega

end Middle

namespace Placement

def frame (x : Placement) := Frame.chop x.o x.i (x.A+x.B-1)

theorem spec (x : Placement) : x.frame.outer = x.o ∧ x.frame.inner = x.i ∧
    x.A + x.B = x.frame.p.length + 1 := by
  have h := gap_length _ _ _ _ x.gap x.top
  simp [border] at h
  obtain ⟨ho, hi, hs⟩ := Frame.chop_spec x.o x.i (x.A+x.B-1) (by omega)
  have := x.left
  exact ⟨ho, hi, by unfold frame; omega⟩

theorem valid (x : Placement) :
    Runs (x.frame.start x.A) x.frame.path (x.frame.stop x.A) := by
  obtain ⟨ho, hi, hs⟩ := x.spec
  rw [← Frame.gap_iff _ _ x.B hs, ho, hi]
  exact x.gap

theorem right_bound (x : Placement) : x.frame.stop x.A + x.frame.z.toNat < (east x.frame.q : Int) := by
  obtain ⟨ho, hi, hs⟩ := x.spec
  rw [← Frame.top_iff _ _ x.B hs, ho, hi]
  exact x.top

def toMiddle (x : Placement) : Middle where
  l := unpack (x.frame.start x.A).toNat x.frame.f x.frame.p
  r := unpack (x.frame.stop x.A).toNat x.frame.z x.frame.q
  path := x.frame.path
  ok := by
    obtain ⟨hl, hr⟩ := x.valid.nonneg
    rw [(unpack_count ..).1, (unpack_count ..).1, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hr]
    exact x.valid

theorem frame_recovery (x : Placement) : x.toMiddle.frame = x.frame := by
  obtain ⟨hl, hr⟩ := x.valid.nonneg
  have pl : (x.frame.start x.A).toNat + 1 + x.frame.f.toNat ≤ east x.frame.p := by
    have := x.left
    unfold Frame.start at *
    omega
  have qr : (x.frame.stop x.A).toNat + 1 + x.frame.z.toNat ≤ east x.frame.q := by
    have := x.right_bound
    omega
  unfold toMiddle Middle.frame
  rw [edge_unpack _ _ _ pl, edge_unpack _ _ _ qr, (unpack_count ..).2, (unpack_count ..).2]

theorem horizontal_recovery (x : Placement) : x.toMiddle.A = x.A := by
  have h := x.toMiddle.start
  rw [x.frame_recovery] at h
  have h' : (x.toMiddle.l.packets.length : Int) = x.frame.start x.A := by
    simp only [toMiddle, (unpack_count ..).1, Int.toNat_of_nonneg x.valid.nonneg.1]
  rw [h'] at h
  unfold Frame.start at h
  omega

@[simp] theorem toPlacement_toMiddle (x : Placement) : x.toMiddle.toPlacement = x := by
  have h := x.toMiddle.time
  rw [x.frame_recovery, x.horizontal_recovery] at h
  obtain ⟨ho, hi, hs⟩ := x.spec
  have hb : x.toMiddle.B = x.B := by omega
  simp only [Middle.toPlacement, x.frame_recovery, x.horizontal_recovery, ho, hi, hb]

end Placement

@[simp] theorem Middle.toMiddle_toPlacement (x : Middle) : x.toPlacement.toMiddle = x := by
  have hf : x.toPlacement.frame = x.frame := by
    simp [Placement.frame, Middle.toPlacement, x.time]
  have hl : x.toPlacement.frame.start x.toPlacement.A = x.l.packets.length := by
    rw [hf]; exact x.start
  have hr : x.toPlacement.frame.stop x.toPlacement.A = x.r.packets.length := by
    rw [hf]; exact x.stop
  simp only [Placement.toMiddle, hl, hr, Int.toNat_natCast]
  simp only [hf, Middle.frame, unpack_edge]

end Wicket
