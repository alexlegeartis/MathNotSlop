import GraphBasic
open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

theorem decompose_runs (w : Word) :
    w=run w.length ∨ ∃ k : ℕ,∃ v : Word,w=run k++[false]++v := by
  induction w with
  | nil=>exact Or.inl rfl
  | cons b w ih=>
    cases b
    · exact Or.inr ⟨0,w,rfl⟩
    · rcases ih with h|⟨k,v,h⟩
      · exact Or.inl (by rw [h]; simp [run,List.replicate_succ])
      · exact Or.inr ⟨k+1,v,by rw [h]; rfl⟩

theorem contains_run {k n : ℕ} (h : k≤n) : Contains (run n) (run k) :=
  ⟨[],run (n-k),by simp [←run_append,Nat.add_sub_of_le h]⟩

theorem contains_mixed_runs {a k n : ℕ} (hk : a≤k) (hn : a≤n) :
    Contains (run k++[false]++run n) (mixed a) := by
  refine ⟨run (k-a),run (n-a),?_⟩
  have he1 : run k=run (k-a)++run a := by rw [←run_append,Nat.sub_add_cancel hk]
  have he2 : run n=run a++run (n-a) := by rw [←run_append,Nat.add_sub_of_le hn]
  conv_lhs=>rw [he1,he2]
  simp [mixed,List.append_assoc]

-- All words are assembled from runs (possibly length zero) separated by one
-- zero. This also handles leading/trailing zero and multiple consecutive zeros.
theorem read_by_runs {α : Type*} (G : Graph α) (start finish : ℕ→α)
    (good : ℕ→Prop) (ok : ℕ→ℕ→Prop)
    (hRun : ∀ n,good n→ Walk G univ (run n) (start n) (finish n))
    (hJoin : ∀ n m,good n→ good m→ ok n m→G (finish n) (start m)=false)
    (w : Word)
    (hGood : ∀ n,Contains w (run n)→ good n)
    (hOk : ∀ n m,Contains w (run n++[false]++run m)→ ok n m) :
    ∃ n m rest,w=run n++rest ∧ good n ∧ good m ∧ Walk G univ w (start n) (finish m) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h len ih=>
    rcases decompose_runs w with h|⟨k,v,h⟩
    · have hg := hGood w.length ⟨[],[],by simpa using h⟩
      refine ⟨w.length,w.length,[],by simpa using h,hg,hg,?_⟩
      rw [h]; simpa only [run_length] using hRun _ hg
    · have hv : Contains w v := ⟨run k++[false],[],by simpa [List.append_assoc] using h⟩
      have hlen : v.length<w.length := by rw [h]; simp [run]; omega
      obtain ⟨n,m,rest,hv',hgn,hgm,hwv⟩ := ih v.length (hlen.trans_eq ‹w.length = len›) v
        (fun n hv'=>hGood n (contains_trans hv hv'))
        (fun n m hv'=>hOk n m (contains_trans hv hv')) rfl
      have hgk : good k := hGood k ⟨[],[false]++v,by simpa [List.append_assoc] using h⟩
      have hok : ok k n := hOk k n ⟨[],rest,by rw [h,hv']; simp [List.append_assoc]⟩
      refine ⟨k,m,[false]++v,by simpa [List.append_assoc] using h,hgk,hgm,?_⟩
      rw [h]
      exact walk_append (walk_append (hRun k hgk) (walk_single (mem_univ _) (mem_univ _)
        (hJoin k n hgk hgn hok))) hwv

theorem run_loop_walk {α : Type*} {G : Graph α} {x : α} (h : G x x=true) (n : ℕ) :
    Walk G univ (run n) x x := by
  induction n with
  | zero=>exact ⟨rfl,mem_univ _⟩
  | succ n ih=>exact ⟨mem_univ _,x,h,ih⟩

theorem run_bridge_walk {α : Type*} {G : Graph α} {h z : α} (hh : G h h=true)
    (hz1 : G z h=true) (hz2 : G h z=true) {n : ℕ} (hn : 2≤n) :
    Walk G univ (run n) z z := by
  have he : run n=[true]++run (n-2)++[true] := by
    change run n=run 1++run (n-2)++run 1
    rw [←run_append,←run_append]
    congr 1; omega
  rw [he]
  exact walk_append (walk_append (walk_single (mem_univ _) (mem_univ _) hz1)
    (run_loop_walk hh _)) (walk_single (mem_univ _) (mem_univ _) hz2)

theorem internal_R_zero {α : Type*} {G : Graph α} (hn : ¬Full G)
    {h z : α} (hh : h∈H G) (hz : z∈R G) (hc : G h z=true)
    {x y : α} (hx : x∈R G) (hy : y∈R G) : G x y=false := by
  by_contra hb
  have hb' : G x y=true := by cases he : G x y <;> simp_all
  have hrev : G z h=true := (cross_symmetric hn hh hz).symm.trans hc
  have hex : ∃ u∈R G,∃ v∈R G,
      G u v=true ∧ G z u=false ∧ G v z=false := by
    by_cases hI : ∃ u∈R G,∃ v∈R G,G u v=true ∧ (u=z ∨ v=z)
    · obtain ⟨u,hu,v,hv,he,hcase⟩ := hI
      have hback : G v u=false := reverse_run_zero hn (k:=1) (walk_single hu hv he)
      refine ⟨u,hu,v,hv,he,?_,?_⟩
      · rcases hcase with h|h
        · rw [h]; exact hz
        · rw [←h]; exact hback
      · rcases hcase with h|h
        · rw [←h]; exact hback
        · rw [h]; exact hz
    · refine ⟨x,hx,y,hy,hb',?_,?_⟩
      · cases he : G z x
        · rfl
        · exact False.elim (hI ⟨z,hz,x,hx,he,Or.inl rfl⟩)
      · cases he : G y z
        · rfl
        · exact False.elim (hI ⟨y,hy,z,hz,he,Or.inr rfl⟩)
  obtain ⟨u,hu,v,hv,he,hzu,hvz⟩ := hex
  have hvu : G v u=false := reverse_run_zero hn (k:=1) (walk_single hu hv he)
  let start : ℕ→α := fun n=>if n=1 then u else z
  let finish : ℕ→α := fun n=>if n=1 then v else z
  have hRun (n : ℕ) : Walk G univ (run n) (start n) (finish n) := by
    by_cases h1 : n=1
    · subst n
      simp only [start,finish,if_pos rfl]
      exact walk_single (mem_univ _) (mem_univ _) he
    · simp [start,finish,h1]
      by_cases h0 : n=0
      · subst n; exact ⟨rfl,mem_univ _⟩
      · exact run_bridge_walk hh hrev hc (by omega)
  have hJoin (n m : ℕ) : G (finish n) (start m)=false := by
    unfold start finish
    split <;> split <;> first | exact hvu | exact hvz | exact hzu | exact hz
  apply hn
  intro w
  obtain ⟨n,m,_,_,_,_,hw⟩ := read_by_runs G start finish (fun _=>True) (fun _ _=>True)
    (fun n _=>hRun n) (fun n m _ _ _=>hJoin n m) w (fun _ _=>trivial) (fun _ _ _=>trivial)
  exact ⟨start n,finish m,hw⟩

theorem internal_H_one {α : Type*} {G : Graph α} (hn : ¬Full G)
    {h z : α} (hh : h∈H G) (hz : z∈R G) (hc : G h z=false)
    {x y : α} (hx : x∈H G) (hy : y∈H G) : G x y=true := by
  have hn' : ¬Full (flipGraph G) := fun hf=>hn (fun w=>(flipReadable G w).mp (hf (swap w)))
  have he : flipGraph G z h=true := by simp [flipGraph,(cross_symmetric hn hh hz).symm.trans hc]
  have hh' : z∈H (flipGraph G) := by rwa [flip_H]
  have hz' : h∈R (flipGraph G) := by rwa [flip_R]
  have hs : flipGraph G x y=false := internal_R_zero hn' hh' hz' he
    (by rwa [flip_R]) (by rwa [flip_R])
  cases hxy : G x y <;> simp_all [flipGraph]

theorem longest_prefix_walk {α : Type*} {G : Graph α} {l : ℕ} {s t : α}
    (h : Walk G (R G) (run l) s t) (n : ℕ) (hn : n≤l) :
    ∃ y,Walk G (R G) (run n) s y := run_walk_prefix h hn

theorem longest_terminal_walk {α : Type*} {G : Graph α} {l : ℕ} {s t : α}
    (h : Walk G (R G) (run l) s t) (n : ℕ) (hn : n≤l) :
    ∃ x,Walk G (R G) (run n) x t := by
  rw [←Nat.sub_add_cancel hn,run_append] at h
  obtain ⟨x,_,hx⟩ := (walk_append_iff _ _ _ _).mp h
  exact ⟨x,hx⟩

theorem longest_end_zero {α : Type*} {G : Graph α} {l : ℕ} {s t : α}
    (h : Walk G (R G) (run l) s t)
    (hmax : ∀ k>l,¬∃ x y,Walk G (R G) (run k) x y)
    {y : α} (hy : y∈R G) : G t y=false := by
  cases he : G t y
  · rfl
  · apply False.elim
    apply hmax (l+1) (by omega)
    refine ⟨s,y,?_⟩
    rw [run_append]
    exact walk_append h (walk_single (walk_end h) hy he)

theorem all_R_language {α : Type*} [Nonempty α] {G : Graph α} (hn : ¬Full G)
    (hR : R G=univ) :
    ∃ a : ℕ,0<a ∧ ∀ w,Readable G w ↔ ¬Contains w (run a) := by
  have hRne : (R G).Nonempty := by rw [hR]; exact univ_nonempty
  obtain ⟨l,⟨s,t,hw⟩,hmax⟩ := exists_longest_R_run hn hRne
  refine ⟨l+1,by omega,?_⟩
  intro w
  constructor
  · intro hw' hc
    obtain ⟨x,y,hxy⟩ := readable_contained hw' hc
    exact hmax (l+1) (by omega) ⟨x,y,hR.symm ▸ hxy⟩
  · intro hav
    classical
    let finish (n : ℕ) : α := if h : n≤l then Classical.choose (longest_prefix_walk hw n h) else s
    have hf (n : ℕ) (h : n<l+1) : Walk G (R G) (run n) s (finish n) := by
      unfold finish
      rw [dif_pos (by omega : n≤l)]
      exact Classical.choose_spec (longest_prefix_walk hw n (by omega))
    have hj (n m : ℕ) (hn' : n<l+1) (_ : m<l+1) : G (finish n) s=false :=
      reverse_run_zero hn (hf n hn')
    have hgood (n : ℕ) (hc : Contains w (run n)) : n<l+1 := by
      by_contra! h
      exact hav (contains_trans hc (contains_run h))
    obtain ⟨n,m,_,_,_,_,h⟩ := read_by_runs G (fun _=>s) finish (fun n=>n<l+1) (fun _ _=>True)
      (fun n hn'=>walk_mono (subset_univ _) (hf n hn'))
      (fun n m hn' hm' _=>hj n m hn' hm') w hgood (fun _ _ _=>trivial)
    exact ⟨s,finish m,h⟩

#print axioms internal_R_zero
#print axioms all_R_language
end BinaryTwoBlock
