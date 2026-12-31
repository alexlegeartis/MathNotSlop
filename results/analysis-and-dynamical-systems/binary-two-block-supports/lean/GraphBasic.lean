import Words
open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

abbrev Graph (α : Type*) := α→α→Bool

def H {α : Type*} (G : Graph α) : Set α := {x | G x x=true}
def R {α : Type*} (G : Graph α) : Set α := {x | G x x=false}

def Walk {α : Type*} (G : Graph α) (S : Set α) : Word→α→α→Prop
| [],x,y=>x=y ∧ x∈S
| b::w,x,z=>x∈S ∧ ∃ y,G x y=b ∧ Walk G S w y z

def Readable {α : Type*} (G : Graph α) (w : Word) : Prop :=
  ∃ x y,Walk G univ w x y

def Full {α : Type*} (G : Graph α) : Prop := ∀ w,Readable G w

def flipGraph {α : Type*} (G : Graph α) : Graph α := fun x y=> !G x y

theorem flip_H {α : Type*} (G : Graph α) : H (flipGraph G)=R G := by
  ext x
  cases h : G x x <;> simp [H,R,flipGraph,h]
theorem flip_R {α : Type*} (G : Graph α) : R (flipGraph G)=H G := by
  ext x
  cases h : G x x <;> simp [H,R,flipGraph,h]

theorem H_or_R {α : Type*} (G : Graph α) (x : α) : x∈H G ∨ x∈R G := by
  cases h : G x x
  · right; exact h
  · left; exact h

theorem H_R_ne {α : Type*} (G : Graph α) {x y : α} (hx : x∈H G) (hy : y∈R G) : x≠y := by
  rintro rfl
  change G x x=true at hx
  change G x x=false at hy
  rw [hx] at hy
  contradiction

@[simp] theorem walk_nil {α : Type*} {G : Graph α} {S : Set α} {x y : α} :
    Walk G S [] x y ↔ x=y ∧ x∈S := Iff.rfl
@[simp] theorem walk_cons {α : Type*} {G : Graph α} {S : Set α} {b : Bool} {w : Word} {x z : α} :
    Walk G S (b::w) x z ↔ x∈S ∧ ∃ y,G x y=b ∧ Walk G S w y z := Iff.rfl

theorem walk_start {α : Type*} {G : Graph α} {S : Set α} {w : Word} {x y : α} (h : Walk G S w x y) :
    x∈S := by cases w <;> first | exact h.2 | exact h.1

theorem walk_end {α : Type*} {G : Graph α} {S : Set α} {w : Word} {x y : α} (h : Walk G S w x y) :
    y∈S := by
  induction w generalizing x with
  | nil=>exact h.1 ▸ h.2
  | cons b w ih=>obtain ⟨_,z,_,hz⟩ := h; exact ih hz

theorem walk_mono {α : Type*} {G : Graph α} {S T : Set α} (hST : S⊆T)
    {w : Word} {x y : α} (h : Walk G S w x y) : Walk G T w x y := by
  induction w generalizing x with
  | nil=>exact ⟨h.1,hST h.2⟩
  | cons b w ih=>obtain ⟨hx,z,hxz,hz⟩ := h; exact ⟨hST hx,z,hxz,ih hz⟩

theorem walk_single {α : Type*} {G : Graph α} {S : Set α} {b : Bool} {x y : α}
    (hx : x∈S) (hy : y∈S) (he : G x y=b) : Walk G S [b] x y :=
  ⟨hx,y,he,rfl,hy⟩

theorem walk_append_iff {α : Type*} {G : Graph α} {S : Set α} (u v : Word) (x z : α) :
    Walk G S (u++v) x z ↔ ∃ y,Walk G S u x y ∧ Walk G S v y z := by
  induction u generalizing x with
  | nil=>
    constructor
    · intro h; exact ⟨x,⟨rfl,walk_start h⟩,h⟩
    · rintro ⟨y,⟨rfl,_⟩,h⟩; exact h
  | cons b u ih=>
    constructor
    · rintro ⟨hx,y,he,h⟩
      obtain ⟨t,hu,hv⟩ := (ih y).mp h
      exact ⟨t,⟨hx,y,he,hu⟩,hv⟩
    · rintro ⟨t,⟨hx,y,he,hu⟩,hv⟩
      exact ⟨hx,y,he,(ih y).mpr ⟨t,hu,hv⟩⟩

theorem walk_append {α : Type*} {G : Graph α} {S : Set α} {u v : Word} {x y z : α}
    (hu : Walk G S u x y) (hv : Walk G S v y z) : Walk G S (u++v) x z :=
  (walk_append_iff u v x z).mpr ⟨y,hu,hv⟩

theorem walk_flip {α : Type*} {G : Graph α} {S : Set α} {w : Word} {x y : α}
    (hw : Walk G S w x y) : Walk (flipGraph G) S (swap w) x y := by
  induction w generalizing x with
  | nil=>exact hw
  | cons b w ih=>
    obtain ⟨hx,z,he,h⟩ := hw
    exact ⟨hx,z,by simp [flipGraph,he],ih h⟩

theorem flipReadable {α : Type*} (G : Graph α) (w : Word) :
    Readable (flipGraph G) (swap w) ↔ Readable G w := by
  constructor
  · rintro ⟨x,y,h⟩
    have hh := walk_flip h
    have he : flipGraph (flipGraph G)=G := by funext x y; simp [flipGraph]
    rw [he,swap_swap] at hh
    exact ⟨x,y,hh⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,walk_flip h⟩

theorem readable_contained {α : Type*} {G : Graph α} {w v : Word} (hw : Readable G w)
    (hv : Contains w v) : Readable G v := by
  obtain ⟨u,z,rfl⟩ := hv
  obtain ⟨x,y,h⟩ := hw
  rw [walk_append_iff] at h
  obtain ⟨t,hu,hz⟩ := h
  obtain ⟨q,_,hv⟩ := (walk_append_iff u v x t).mp hu
  exact ⟨q,t,hv⟩

theorem empty_readable {α : Type*} [Nonempty α] (G : Graph α) : Readable G [] := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨x,x,rfl,mem_univ _⟩

theorem full_out {α : Type*} {G : Graph α} {S : Set α} (hne : S.Nonempty)
    (h : ∀ x∈S,∀ b : Bool,∃ y∈S,G x y=b) : Full G := by
  have hh (w : Word) (x : α) (hx : x∈S) : ∃ y,Walk G S w x y := by
    induction w generalizing x with
    | nil=>exact ⟨x,rfl,hx⟩
    | cons b w ih=>
      obtain ⟨z,hz,he⟩ := h x hx b
      obtain ⟨y,hy⟩ := ih z hz
      exact ⟨y,hx,z,he,hy⟩
  obtain ⟨x,hx⟩ := hne
  intro w
  obtain ⟨y,hy⟩ := hh w x hx
  exact ⟨x,y,walk_mono (subset_univ _) hy⟩

theorem full_in {α : Type*} {G : Graph α} {S : Set α} (hne : S.Nonempty)
    (h : ∀ y∈S,∀ b : Bool,∃ x∈S,G x y=b) : Full G := by
  have hh (w : Word) (y : α) (hy : y∈S) : ∃ x,Walk G S w x y := by
    induction w using List.reverseRecOn generalizing y with
    | nil=>exact ⟨y,rfl,hy⟩
    | append_singleton w b ih=>
      obtain ⟨z,hz,he⟩ := h y hy b
      obtain ⟨x,hx⟩ := ih z hz
      exact ⟨x,walk_append hx (walk_single hz hy he)⟩
  obtain ⟨y,hy⟩ := hne
  intro w
  obtain ⟨x,hx⟩ := hh w y hy
  exact ⟨x,y,walk_mono (subset_univ _) hx⟩

theorem cross_symmetric {α : Type*} {G : Graph α} (hn : ¬Full G) {h z : α}
    (hh : h∈H G) (hz : z∈R G) : G h z=G z h := by
  by_contra he
  cases h1 : G h z <;> cases h2 : G z h
  · exact he (h1.trans h2.symm)
  · apply hn
    apply full_out (S:={h,z}) ⟨h,by simp⟩
    intro x hx b
    simp at hx
    rcases hx with hx|hx <;> subst x <;> cases b
    · exact ⟨z,by simp,h1⟩
    · exact ⟨h,by simp,hh⟩
    · exact ⟨z,by simp,hz⟩
    · exact ⟨h,by simp,h2⟩
  · apply hn
    apply full_in (S:={h,z}) ⟨h,by simp⟩
    intro x hx b
    simp at hx
    rcases hx with hx|hx <;> subst x <;> cases b
    · exact ⟨z,by simp,h2⟩
    · exact ⟨h,by simp,hh⟩
    · exact ⟨z,by simp,hz⟩
    · exact ⟨h,by simp,h1⟩
  · exact he (h1.trans h2.symm)

theorem run_append (a b : ℕ) : run (a+b)=run a++run b := List.replicate_add _ _ _

theorem run_walk_prefix {α : Type*} {G : Graph α} {S : Set α} {n m : ℕ} {x y : α}
    (h : Walk G S (run n) x y) (hm : m≤n) :
    ∃ z,Walk G S (run m) x z := by
  rw [←Nat.add_sub_of_le hm,run_append] at h
  obtain ⟨z,hz,_⟩ := (walk_append_iff _ _ _ _).mp h
  exact ⟨z,hz⟩

theorem run_to_arbitrary {α : Type*} {G : Graph α} {S : Set α}
    (hloops : ∀ x∈S,G x x=false) (w : Word) {x y : α}
    (h : Walk G S (run (w.count true)) x y) : Walk G S w x y := by
  induction w generalizing x with
  | nil=>exact h
  | cons b w ih=>
    cases b
    · have h' : Walk G S (run (w.count true)) x y := by simpa using h
      exact ⟨walk_start h',x,hloops x (walk_start h'),ih h'⟩
    · have h' : Walk G S (true::run (w.count true)) x y := by simpa [run,List.replicate_succ] using h
      obtain ⟨hx,z,he,hz⟩ := h'
      exact ⟨hx,z,he,ih hz⟩

theorem full_of_cycle {α : Type*} {G : Graph α} {S : Set α} {k : ℕ} {x : α}
    (hk : 0<k) (hloops : ∀ x∈S,G x x=false)
    (h : Walk G S (run k) x x) : Full G := by
  have hh (n : ℕ) : Walk G S (run (n*k)) x x := by
    induction n with
    | zero=>simp [run]; exact walk_start h
    | succ n ih=>rw [Nat.succ_mul,run_append]; exact walk_append ih h
  intro w
  obtain ⟨y,hy⟩ := run_walk_prefix (hh (w.count true)) (Nat.le_mul_of_pos_right _ hk)
  exact ⟨x,y,walk_mono (subset_univ _) (run_to_arbitrary hloops w hy)⟩

theorem reverse_run_zero {α : Type*} {G : Graph α} (hn : ¬Full G)
    {k : ℕ} {x y : α} (h : Walk G (R G) (run k) x y) : G y x=false := by
  cases he : G y x
  · rfl
  · apply False.elim
    apply hn
    have hh := walk_append h (walk_single (walk_end h) (walk_start h) he)
    apply full_of_cycle (k:=k+1) (by omega) (fun _ hx=>hx)
    rw [run_append]
    exact hh

theorem exists_longest_R_run {α : Type*} [Nonempty α] {G : Graph α} (hn : ¬Full G)
    (hR : (R G).Nonempty) :
    ∃ l : ℕ, (∃ x y,Walk G (R G) (run l) x y) ∧
      ∀ k>l,¬∃ x y,Walk G (R G) (run k) x y := by
  classical
  have h0 : ∃ x y,Walk G (R G) (run 0) x y := by
    obtain ⟨x,hx⟩ := hR
    exact ⟨x,x,rfl,hx⟩
  have hb : ∃ n : ℕ, ¬∃ x y,Walk G (R G) (run n) x y := by
    unfold Full at hn
    push_neg at hn
    obtain ⟨w,hw⟩ := hn
    refine ⟨w.count true,?_⟩
    rintro ⟨x,y,h⟩
    exact hw ⟨x,y,walk_mono (subset_univ _) (run_to_arbitrary (fun _ h=>h) w h)⟩
  let n := Nat.find hb
  have hn0 : 0<n := by
    by_contra! h
    have h' : n=0 := by omega
    have hh := Nat.find_spec hb
    change ¬∃ x y,Walk G (R G) (run n) x y at hh
    rw [h'] at hh
    exact hh h0
  refine ⟨n-1,?_,?_⟩
  · by_contra h
    exact Nat.find_min hb (show n-1<Nat.find hb by change n-1<n; omega) h
  · intro k hk
    rintro ⟨x,y,h⟩
    obtain ⟨z,hz⟩ := run_walk_prefix h (show n≤k by omega)
    exact Nat.find_spec hb ⟨x,z,hz⟩

#print axioms cross_symmetric
#print axioms exists_longest_R_run
end BinaryTwoBlock
