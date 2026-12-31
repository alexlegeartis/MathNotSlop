import FiniteClassify
open Set Function
namespace BinaryTwoBlock

theorem walk_map {α β : Type*} {G : Graph α} {G' : Graph β} {S : Set α} {T : Set β}
    (f : α→β) (hm : ∀ x∈S,f x∈T) (he : ∀ x∈S,∀ y∈S,G' (f x) (f y)=G x y)
    {w : Word} {x y : α} (hw : Walk G S w x y) : Walk G' T w (f x) (f y) := by
  induction w generalizing x with
  | nil=>exact ⟨congrArg f hw.1,hm x hw.2⟩
  | cons b w ih=>
    obtain ⟨hx,z,hxz,hzy⟩ := hw
    exact ⟨hm x hx,f z,(he x hx z (walk_start hzy)).trans hxz,ih hzy⟩

def chainGraph (a : ℕ) : Graph (Fin a) := fun x y=>decide (y.val=x.val+1)
theorem chain_walk {a n : ℕ} {x y : Fin a} :
    Walk (chainGraph a) univ (run n) x y ↔ y.val=x.val+n := by
  induction n generalizing x with
  | zero=>simp [run,Fin.ext_iff,eq_comm]
  | succ n ih=>
    change Walk (chainGraph a) univ (true::run n) x y ↔ _
    constructor
    · rintro ⟨_,z,hz,hzy⟩
      have hh : z.val=x.val+1 := by simpa [chainGraph] using hz
      have ht := ih.mp hzy
      omega
    · intro h
      let z : Fin a := ⟨x.val+1,by omega⟩
      exact ⟨mem_univ _,z,by simp [chainGraph,z],ih.mpr (by dsimp [z]; omega)⟩

theorem chain_run_readable {a n : ℕ} (ha : 0<a) :
    Readable (chainGraph a) (run n) ↔ n<a := by
  constructor
  · rintro ⟨x,y,h⟩
    have := chain_walk.mp h
    omega
  · intro hn
    exact ⟨⟨0,ha⟩,⟨n,hn⟩,chain_walk.mpr (by simp)⟩

theorem run_realization {a : ℕ} (ha : 0<a) :
    AvoidLanguage (Readable (chainGraph a)) (run a) := by
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have hn : ¬Full (chainGraph a) := fun h=>by have := (chain_run_readable ha).mp (h (run a)); omega
  have hr : R (chainGraph a)=univ := by ext x; simp [R,chainGraph]
  obtain ⟨k,hk,h⟩ := all_R_language hn hr
  have hka : k≤a := by
    have hc : Contains (run a) (run k) := by by_contra h'; exact (Nat.lt_irrefl a) ((chain_run_readable ha).mp ((h _).mpr h'))
    simpa [run_length] using contains_length hc
  have hak : a≤k := by
    by_contra! hlt
    exact (h (run k)).mp ((chain_run_readable ha).mpr hlt) (contains_refl _)
  have he : k=a := by omega
  rwa [he] at h

def mixedGraph (a : ℕ) : Graph (Option (Fin a))
| none,none=>true
| some x,some y=>chainGraph a x y
| _,_=>false

theorem mixed_H {a : ℕ} : H (mixedGraph a)={none} := by
  ext x
  cases x <;> simp [H,mixedGraph,chainGraph]

theorem mixed_R {a : ℕ} : R (mixedGraph a)={x | x.isSome} := by
  ext x
  cases x <;> simp [R,mixedGraph,chainGraph]

theorem mixed_run_positive {a n : ℕ} {x y : Option (Fin a)}
    (hn : 0<n) (hw : Walk (mixedGraph a) univ (run n) x y) :
    (x=none ∧ y=none) ∨ ∃ u v : Fin a,x=some u ∧ y=some v ∧ v.val=u.val+n := by
  induction n generalizing x with
  | zero=>omega
  | succ n ih=>
    change Walk (mixedGraph a) univ (true::run n) x y at hw
    obtain ⟨_,z,he,hzy⟩ := hw
    by_cases h0 : n=0
    · subst n
      obtain ⟨rfl,_⟩ := hzy
      cases x <;> cases z <;> simp_all [mixedGraph,chainGraph]
    · rcases ih (by omega) hzy with ⟨rfl,rfl⟩|⟨u,v,rfl,rfl,huv⟩
      · cases x <;> simp_all [mixedGraph]
      · cases x with
        | none=>simp [mixedGraph] at he
        | some t=>
          right
          refine ⟨t,v,rfl,rfl,?_⟩
          have ht : u.val=t.val+1 := by simpa [mixedGraph,chainGraph] using he
          omega

theorem mixed_missing {a : ℕ} (ha : 0<a) : ¬Readable (mixedGraph a) (mixed a) := by
  rintro ⟨x,y,h⟩
  unfold mixed at h
  obtain ⟨u,htail,hpost⟩ := (walk_append_iff _ _ _ _).mp h
  obtain ⟨z,hpre,hzero⟩ := (walk_append_iff _ _ _ _).mp htail
  have h1 := mixed_run_positive ha hpre
  have h2 := mixed_run_positive ha hpost
  have hz : z=none := by
    rcases h1 with h|⟨i,j,_,_,he⟩
    · exact h.2
    · omega
  have hu : u=none := by
    rcases h2 with h|⟨i,j,_,_,he⟩
    · exact h.1
    · omega
  subst z; subst u
  obtain ⟨_,v,he,hv⟩ := hzero
  have hvn : v=none := hv.1
  subst v
  simp [mixedGraph] at he

theorem mixed_prefix_readable {a k : ℕ} (ha : 0<a) (hk : k<a) :
    Readable (mixedGraph a) (mixed k) := by
  have hc : Walk (chainGraph a) univ (run k) ⟨0,ha⟩ ⟨k,hk⟩ := chain_walk.mpr (by simp)
  have hsc : Walk (mixedGraph a) univ (run k) (some ⟨0,ha⟩) (some ⟨k,hk⟩) :=
    walk_map some (fun _ _=>mem_univ _) (fun _ _ _ _=>rfl) hc
  have hn (n : ℕ) : Walk (mixedGraph a) univ (run n) none none := by
    induction n with
    | zero=>exact ⟨rfl,mem_univ _⟩
    | succ n ih=>exact ⟨mem_univ _,none,rfl,ih⟩
  exact ⟨_,_,walk_append (walk_append hsc (walk_single (mem_univ _) (mem_univ _) rfl)) (hn k)⟩

theorem mixed_realization {a : ℕ} (ha : 0<a) :
    AvoidLanguage (Readable (mixedGraph a)) (mixed a) := by
  have hn : ¬Full (mixedGraph a) := fun h=>mixed_missing ha (h _)
  have hh : (H (mixedGraph a)).Nonempty := ⟨none,rfl⟩
  have hr : (R (mixedGraph a)).Nonempty := ⟨some ⟨0,ha⟩,by simp [R,mixedGraph,chainGraph]⟩
  have hz : CrossZero (mixedGraph a) := by
    intro x hx y hy
    rw [mixed_H] at hx
    rw [mixed_R] at hy
    have hx' : x=none := by simpa using hx
    subst x
    cases y <;> simp_all [mixedGraph]
  obtain ⟨k,hk,h⟩ := crossZero_language hn hh hr hz
  have hka : k≤a := by
    have hc : Contains (mixed a) (mixed k) := by
      by_contra h'; exact mixed_missing ha ((h _).mpr h')
    have hl := contains_length hc
    rw [mixed_length,mixed_length] at hl
    omega
  have hak : a≤k := by
    by_contra! hlt
    exact (h (mixed k)).mp (mixed_prefix_readable ha hlt) (contains_refl _)
  have he : k=a := by omega
  rwa [he] at h

def minGraph (m : ℕ) : Graph (Fin m) := fun x y=>decide (min x.val y.val % 2=1)
def positiveVerts (m : ℕ) : Set (Fin m) := {x | 0<x.val}
theorem minGraph_true_pos {m : ℕ} {x y : Fin m} (h : minGraph m x y=true) :
    x∈positiveVerts m ∧ y∈positiveVerts m := by
  simp [minGraph] at h
  change 0<x.val ∧ 0<y.val
  constructor <;> by_contra! hn
  · have hx : x.val=0 := by omega
    simp [hx] at h
  · have hy : y.val=0 := by omega
    simp [hy] at h

theorem alt_walk_positive {m a : ℕ} {x y : Fin m}
    (h : Walk (minGraph m) univ (alt a) x y) :
    Walk (minGraph m) (positiveVerts m) (alt a) x y := by
  induction a generalizing x with
  | zero=>
    obtain ⟨_,z,he,hz⟩ := h
    obtain ⟨rfl,_⟩ := hz
    obtain ⟨hx,hy⟩ := minGraph_true_pos he
    exact walk_single hx hy he
  | succ a ih=>
    obtain ⟨_,u,he,_,v,h0,hv⟩ := h
    obtain ⟨hx,hu⟩ := minGraph_true_pos he
    exact ⟨hx,u,he,hu,v,h0,ih hv⟩

def down (m : ℕ) (x : Fin (m+2)) : Fin (m+1) :=
  ⟨x.val-1,by have := x.isLt; omega⟩
theorem down_color {m : ℕ} {x y : Fin (m+2)}
    (hx : x∈positiveVerts _) (hy : y∈positiveVerts _) :
    minGraph (m+1) (down m x) (down m y)= !(minGraph (m+2) x y) := by
  change 0<x.val at hx
  change 0<y.val at hy
  unfold minGraph down
  simp only [Fin.val_mk]
  have hm : min (x.val-1) (y.val-1) + 1 = min x.val y.val := by omega
  have hp : (min (x.val-1) (y.val-1)) % 2 = 0 ∨ (min (x.val-1) (y.val-1)) % 2=1 := by omega
  rcases hp with hp|hp
  · have hn : min x.val y.val % 2=1 := by omega
    simp [hp,hn]
  · have hn : min x.val y.val % 2=0 := by omega
    simp [hp,hn]

theorem alt_missing_min (a : ℕ) : ¬Readable (minGraph (a+1)) (alt a) := by
  induction a with
  | zero=>
    rintro ⟨x,y,_,z,he,_⟩
    have hh := minGraph_true_pos he
    have hhx : 0<x.val := hh.1
    omega
  | succ a ih=>
    rintro ⟨x,y,h⟩
    have hp := alt_walk_positive h
    rw [alt_sandwich] at hp
    obtain ⟨v,hrest,_⟩ := (walk_append_iff _ _ _ _).mp hp
    obtain ⟨u,_,hmid⟩ := (walk_append_iff _ _ _ _).mp hrest
    have hf := walk_flip hmid
    rw [swap_swap] at hf
    apply ih
    refine ⟨down a u,down a v,walk_map (down a) (fun _ _=>mem_univ _) ?_ hf⟩
    intro p hp q hq
    exact down_color hp hq

theorem up_color {m : ℕ} (x y : Fin m) :
    minGraph (m+1) x.succ y.succ= !(minGraph m x y) := by
  unfold minGraph
  simp only [Fin.val_succ]
  have hm : min (x.val+1) (y.val+1) = min x.val y.val + 1 := by omega
  have hp : min x.val y.val % 2=0 ∨ min x.val y.val % 2=1 := by omega
  rcases hp with hp|hp <;> simp [hm,hp,Nat.add_mod]

theorem alt_readable_min (a : ℕ) : Readable (minGraph (a+2)) (alt a) := by
  induction a with
  | zero=>exact ⟨1,1,walk_single (mem_univ _) (mem_univ _) (by decide)⟩
  | succ a ih=>
    obtain ⟨x,y,h⟩ := ih
    let j : Fin (a+3) := ⟨1,by omega⟩
    have hmid : Walk (minGraph (a+3)) univ (swap (alt a)) x.succ y.succ :=
      walk_map Fin.succ (fun _ _=>mem_univ _) (fun p _ q _=>up_color p q) (walk_flip h)
    have hleft : minGraph (a+3) j x.succ=true := by
      simp only [minGraph,j,Fin.val_mk,Fin.val_succ]
      simp [show min 1 (x.val+1)=1 from by omega]
    have hright : minGraph (a+3) y.succ j=true := by
      simp only [minGraph,j,Fin.val_mk,Fin.val_succ]
      simp [show min (y.val+1) 1=1 from by omega]
    rw [alt_sandwich]
    exact ⟨j,j,walk_append (walk_append (walk_single (mem_univ _) (mem_univ _) hleft) hmid)
      (walk_single (mem_univ _) (mem_univ _) hright)⟩

theorem swap_alt_readable_min (a : ℕ) : Readable (minGraph (a+2)) (swap (alt (a+1))) := by
  obtain ⟨x,y,h⟩ := alt_readable_min a
  let j : Fin (a+2) := ⟨0,by omega⟩
  rw [alt_sandwich,swap_append,swap_append,swap_swap]
  change Readable (minGraph (a+2)) ([false]++alt a++[false])
  have hl : minGraph (a+2) j x=false := by simp [minGraph,j]
  have hr : minGraph (a+2) y j=false := by simp [minGraph,j]
  exact ⟨j,j,walk_append (walk_append (walk_single (mem_univ _) (mem_univ _) hl) h)
    (walk_single (mem_univ _) (mem_univ _) hr)⟩

theorem alt_realization {a : ℕ} (ha : 0<a) :
    AvoidLanguage (Readable (minGraph (a+1))) (alt a) := by
  letI : Nonempty (Fin (a+1)) := ⟨⟨0,by omega⟩⟩
  have hn : ¬Full (minGraph (a+1)) := fun h=>alt_missing_min a (h _)
  by_cases ha1 : a=1
  · subst a
    have hG : ∀ x y : Fin 2,minGraph 2 x y=(if x=1 ∧ y=1 then true else false) := by decide
    have hh : (H (minGraph 2)).Nonempty := ⟨1,rfl⟩
    have hr : (R (minGraph 2)).Nonempty := ⟨0,rfl⟩
    have hz : CrossZero (minGraph 2) := by
      intro x hx y hy
      change minGraph 2 x x=true at hx
      change minGraph 2 y y=false at hy
      fin_cases x <;> fin_cases y <;> simp_all [minGraph]
    obtain ⟨k,hk,h⟩ := crossZero_language hn hh hr hz
    have hc : Contains (alt 1) (mixed k) := by
      by_contra he; exact alt_missing_min 1 ((h _).mpr he)
    have hl := contains_length hc
    rw [alt_length,mixed_length] at hl
    have he : k=1 := by omega
    rw [he] at h
    exact h
  · let h : Fin (a+1) := ⟨1,by omega⟩
    let z : Fin (a+1) := ⟨2,by omega⟩
    let o : Fin (a+1) := ⟨0,by omega⟩
    have hh : h∈H (minGraph (a+1)) := by rfl
    have hz : z∈R (minGraph (a+1)) := by change minGraph (a+1) z z=false; simp [minGraph,z]
    have ho : o∈R (minGraph (a+1)) := by rfl
    have h1 : minGraph (a+1) h z=true := by rfl
    have h0 : minGraph (a+1) h o=false := by rfl
    obtain ⟨b,k,hk,hL⟩ := alternating_language hn hh hz h1 hh ho h0
    have hc : Contains (alt a) (altFrom b k) := by
      by_contra he; exact alt_missing_min a ((hL _).mpr he)
    have hl := contains_length hc
    have hka : k≤a := by
      cases b
      · rw [altFrom_false,swap_length,alt_length,alt_length] at hl; omega
      · rw [altFrom_true,alt_length,alt_length] at hl; omega
    have hread : Readable (minGraph (a+1)) (alt (a-1)) := by
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      subst a
      simpa using alt_readable_min n
    have hswap : Readable (minGraph (a+1)) (swap (alt a)) := by
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      subst a
      exact swap_alt_readable_min n
    cases b
    · rw [altFrom_false] at hL
      exact False.elim ((hL _).mp (readable_contained hswap ((contains_swap_iff _ _).mpr (alt_contains hka))) (contains_refl _))
    · rw [altFrom_true] at hL
      have hak : a≤k := by
        by_contra! hlt
        exact (hL _).mp (readable_contained hread (alt_contains (by omega : k≤a-1))) (contains_refl _)
      have he : k=a := by omega
      rwa [he] at hL

theorem full_realization : Full (fun x _ : Bool=>x) := by
  apply full_in (S:=univ) ⟨true,mem_univ _⟩
  intro y _ b
  exact ⟨b,mem_univ _,rfl⟩

@[simp] theorem flip_flip {α : Type*} (G : Graph α) : flipGraph (flipGraph G)=G := by funext x y; simp [flipGraph]

theorem all_patterns_realizable {p : Word} (hp : Pattern p) :
    ∃ (m : ℕ) (_ : 0<m) (G : Graph (Fin m)), AvoidLanguage (Readable G) p := by
  classical
  obtain ⟨a,ha,h|h|h|h|h|h⟩ := hp
  · subst p
    exact ⟨a,ha,chainGraph a,run_realization ha⟩
  · subst p
    let e := (Fintype.equivFin (Option (Fin a))).symm
    let G : Graph (Fin (Fintype.card (Option (Fin a)))) := fun x y=>mixedGraph a (e x) (e y)
    refine ⟨_,by simp, G,?_⟩
    intro w
    rw [←mixed_realization ha w]
    constructor
    · rintro ⟨x,y,h⟩
      exact ⟨e x,e y,walk_map e (fun _ _=>mem_univ _) (fun _ _ _ _=>rfl) h⟩
    · rintro ⟨x,y,h⟩
      exact ⟨e.symm x,e.symm y,walk_map e.symm (fun _ _=>mem_univ _) (fun _ _ _ _=>by simp [G]) h⟩
  · subst p
    exact ⟨a+1,by omega,minGraph (a+1),alt_realization ha⟩
  · subst p
    exact ⟨a,ha,flipGraph (chainGraph a),flip_language _ _ (by simpa only [flip_flip] using run_realization ha)⟩
  · subst p
    let e := (Fintype.equivFin (Option (Fin a))).symm
    let G : Graph (Fin (Fintype.card (Option (Fin a)))) := fun x y=>mixedGraph a (e x) (e y)
    have hG : AvoidLanguage (Readable G) (mixed a) := by
      intro w
      rw [←mixed_realization ha w]
      constructor
      · rintro ⟨x,y,h⟩
        exact ⟨e x,e y,walk_map e (fun _ _=>mem_univ _) (fun _ _ _ _=>rfl) h⟩
      · rintro ⟨x,y,h⟩
        exact ⟨e.symm x,e.symm y,walk_map e.symm (fun _ _=>mem_univ _) (fun _ _ _ _=>by simp [G]) h⟩
    exact ⟨_,by simp,flipGraph G,flip_language _ _ (by simpa only [flip_flip] using hG)⟩
  · subst p
    exact ⟨a+1,by omega,flipGraph (minGraph (a+1)),flip_language _ _ (by simpa only [flip_flip] using alt_realization ha)⟩

#print axioms all_patterns_realizable
end BinaryTwoBlock
