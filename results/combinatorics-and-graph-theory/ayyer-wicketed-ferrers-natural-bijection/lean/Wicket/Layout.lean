import Wicket.Packets

/-! Allocate the packets to the minimum and to the unmatched letters. -/
namespace Wicket

structure Side where
  packets : List Nat
  u : Nat
  v : Nat
  free : Word

def Side.size (s : Side) := cost s.packets + s.u + s.v + s.free.length

structure Middle where
  l : Side
  r : Side
  path : List Pair
  ok : Runs l.packets.length path r.packets.length

def Middle.size (x : Middle) := 8 + x.l.size + x.r.size + 2*x.path.length

/-- Independent parameters shared by the source and target constructions. -/
structure Layout where
  first : Word
  second : Word
  alt : Alternating
  left : Marked
  right : Marked
  center : Dyck
  path : Dyck

structure Words where
  first : Word
  second : Word
  third : Word
  fourth : Word
  path : Dyck

def Words.size (t : Words) :=
  8+t.first.length+t.second.length+t.third.length+t.fourth.length+t.path.val.length

def layoutWords (x : Layout) : Words :=
  ⟨x.first, x.second, x.alt.emit, join ⟨x.left.emit, x.center, x.right.emit⟩, x.path⟩

def readWords (t : Words) : Layout :=
  let p := split t.fourth
  ⟨t.first, t.second, Alternating.parse t.third, Marked.parse p.left,
    Marked.parse p.right, p.center, t.path⟩

@[simp] theorem read_layout (x : Layout) : readWords (layoutWords x) = x := by
  simp [readWords, layoutWords]

@[simp] theorem parts_eta {α : Type} [Steps α] (p : Parts α) :
    (⟨p.left, p.center, p.right⟩ : Parts α) = p := rfl

@[simp] theorem layout_read (t : Words) : layoutWords (readWords t) = t := by
  simp [readWords, layoutWords]

def assemble (x : Layout) : Middle where
  l := ⟨x.alt.both.map Prod.fst ++ x.left.groups.map Prod.fst, x.alt.u, x.left.tail, x.first⟩
  r := ⟨x.alt.both.map Prod.snd ++ x.right.groups.map Prod.fst, x.alt.w, x.right.tail, x.second⟩
  path := join ⟨x.left.groups.map Prod.snd, fuse x.center x.path, x.right.groups.map Prod.snd⟩
  ok := by
    rw [runs_join]
    exact ⟨x.alt.both.length, by simp, by simp⟩

def arrange (x : Middle) : Layout :=
  let p := split x.path
  let m := x.l.packets.length - p.left.length
  let pair := (x.l.packets.take m).zip (x.r.packets.take m)
  let left := (x.l.packets.drop m).zip p.left
  let right := (x.r.packets.drop m).zip p.right
  ⟨x.l.free, x.r.free, ⟨x.l.u, pair, x.r.u⟩, ⟨left, x.l.v⟩, ⟨right, x.r.v⟩,
    (fork p.center).1, (fork p.center).2⟩

@[simp] theorem zip_projections {α β : Type} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l <;> simp_all

private theorem take_map_append {α β : Type} (l : List α) (f : α → β) (r : List β) :
    (l.map f ++ r).take l.length = l.map f := by
  rw [← List.length_map (f := f) (as := l), List.take_left]

private theorem drop_map_append {α β : Type} (l : List α) (f : α → β) (r : List β) :
    (l.map f ++ r).drop l.length = r := by
  rw [← List.length_map (f := f) (as := l), List.drop_left]

@[simp] theorem arrange_assemble (x : Layout) : arrange (assemble x) = x := by
  simp only [arrange, assemble, split_join, List.length_append, List.length_map,
    Nat.add_sub_cancel, take_map_append, drop_map_append, zip_projections, fork_fuse]

@[simp] theorem assemble_arrange (x : Middle) : assemble (arrange x) = x := by
  obtain ⟨m, hl, hr⟩ := (runs_split ..).mp x.ok
  have hm : x.l.packets.length - (split x.path).left.length = m := by omega
  have hu : (x.l.packets.take m).length = (x.r.packets.take m).length := by
    simp only [List.length_take]; omega
  have hv : (x.l.packets.drop m).length = (split x.path).left.length := by
    rw [List.length_drop]; omega
  have hw : (x.r.packets.drop m).length = (split x.path).right.length := by
    rw [List.length_drop]; omega
  simp only [assemble, arrange, hm, List.map_fst_zip (Nat.le_of_eq hu), List.map_snd_zip (Nat.le_of_eq hu.symm),
    List.map_fst_zip (Nat.le_of_eq hv), List.map_snd_zip (Nat.le_of_eq hv.symm), List.map_fst_zip (Nat.le_of_eq hw),
    List.map_snd_zip (Nat.le_of_eq hw.symm), List.take_append_drop, fuse_fork, parts_eta, join_split]

theorem layout_weight (x : Layout) : (assemble x).size = (layoutWords x).size := by
  simp only [Middle.size, Side.size, Words.size, assemble, layoutWords, join_length, cost_append,
    Alternating.length, Marked.length]
  have h := fuse_length x.center x.path
  omega

def Middle.encode (x : Middle) : Words := layoutWords (arrange x)
def Words.decode (t : Words) : Middle := assemble (readWords t)

@[simp] theorem decode_encode (x : Middle) : x.encode.decode = x := by
  simp [Middle.encode, Words.decode]

@[simp] theorem encode_decode (t : Words) : t.decode.encode = t := by
  simp [Middle.encode, Words.decode]

theorem middle_weight (x : Middle) : x.size = x.encode.size := by
  simpa only [assemble_arrange] using layout_weight (arrange x)

end Wicket
