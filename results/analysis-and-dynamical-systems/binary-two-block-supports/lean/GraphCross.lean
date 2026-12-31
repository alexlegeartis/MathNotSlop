import GraphRuns
open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

def CrossZero {α : Type*} (G : Graph α) : Prop :=
  ∀ h∈H G,∀ z∈R G,G h z=false

theorem crossZero_reverse {α : Type*} {G : Graph α} (hn : ¬Full G) (hz0 : CrossZero G)
    {h z : α} (hh : h∈H G) (hz : z∈R G) : G z h=false :=
  (cross_symmetric hn hh hz).symm.trans (hz0 h hh z hz)

theorem run_stays_R {α : Type*} {G : Graph α} (hn : ¬Full G) (hz0 : CrossZero G)
    {n : ℕ} {x y : α} (hx : x∈R G) (hw : Walk G univ (run n) x y) :
    Walk G (R G) (run n) x y := by
  induction n generalizing x with
  | zero=>exact ⟨hw.1,hx⟩
  | succ n ih=>
    obtain ⟨_,z,he,h⟩ := hw
    have hz : z∈R G := by
      rcases H_or_R G z with hz|hz
      · have := crossZero_reverse hn hz0 hz hx
        rw [he] at this
        contradiction
      · exact hz
    exact ⟨hx,z,he,ih hz h⟩

theorem run_stays_H {α : Type*} {G : Graph α} (hz0 : CrossZero G)
    {n : ℕ} {x y : α} (hx : x∈H G) (hw : Walk G univ (run n) x y) :
    Walk G (H G) (run n) x y := by
  induction n generalizing x with
  | zero=>exact ⟨hw.1,hx⟩
  | succ n ih=>
    obtain ⟨_,z,he,h⟩ := hw
    have hz : z∈H G := by
      rcases H_or_R G z with hz|hz
      · exact hz
      · have := hz0 x hx z hz
        rw [he] at this
        contradiction
    exact ⟨hx,z,he,ih hz h⟩

theorem long_run_H {α : Type*} {G : Graph α} (hn : ¬Full G) (hz0 : CrossZero G)
    {l n : ℕ} (hmax : ∀ k>l,¬∃ x y,Walk G (R G) (run k) x y)
    (hln : l<n) {x y : α} (hw : Walk G univ (run n) x y) :
    x∈H G ∧ y∈H G := by
  rcases H_or_R G x with hx|hx
  · exact ⟨hx,walk_end (run_stays_H hz0 hx hw)⟩
  · exact False.elim (hmax n hln ⟨x,y,run_stays_R hn hz0 hx hw⟩)

theorem crossZero_language {α : Type*} [Nonempty α] {G : Graph α} (hn : ¬Full G)
    (hH : (H G).Nonempty) (hR : (R G).Nonempty) (hz0 : CrossZero G) :
    ∃ a : ℕ,0<a ∧ ∀ w,Readable G w ↔ ¬Contains w (mixed a) := by
  classical
  obtain ⟨h,hh⟩ := hH
  obtain ⟨z,hz⟩ := hR
  have hHone (x y : α) (hx : x∈H G) (hy : y∈H G) : G x y=true :=
    internal_H_one hn hh hz (hz0 _ hh _ hz) hx hy
  obtain ⟨l,⟨s,t,hrun⟩,hmax⟩ := exists_longest_R_run hn ⟨z,hz⟩
  have htR := walk_end hrun
  have hzForbidden : ¬Readable G (mixed (l+1)) := by
    rintro ⟨x,y,hw⟩
    unfold mixed at hw
    obtain ⟨u,hpre,hsuf⟩ := (walk_append_iff _ _ _ _).mp hw
    obtain ⟨q,hfirst,hzero⟩ := (walk_append_iff _ _ _ _).mp hpre
    obtain ⟨_,hq⟩ := long_run_H hn hz0 hmax (by omega) hfirst
    obtain ⟨hu,_⟩ := long_run_H hn hz0 hmax (by omega) hsuf
    have hqu : G q u=false := by
      obtain ⟨_,v,he,hv⟩ := hzero
      rw [hv.1] at he
      exact he
    rw [hHone q u hq hu] at hqu
    contradiction
  refine ⟨l+1,by omega,?_⟩
  intro w
  constructor
  · intro hw hc
    exact hzForbidden (readable_contained hw hc)
  · intro hav
    let start (n : ℕ) : α := if hn : n≤l then Classical.choose (longest_terminal_walk hrun n hn) else h
    let finish (n : ℕ) : α := if n≤l then t else h
    have hsmall (n : ℕ) (hn' : n≤l) : Walk G (R G) (run n) (start n) t := by
      unfold start
      rw [dif_pos hn']
      exact Classical.choose_spec (longest_terminal_walk hrun n hn')
    have hRun (n : ℕ) : Walk G univ (run n) (start n) (finish n) := by
      by_cases hn' : n≤l
      · rw [show finish n=t by simp [finish,hn']]
        exact walk_mono (subset_univ _) (hsmall n hn')
      · simp [start,finish,hn']
        exact run_loop_walk hh n
    have hJoin (n m : ℕ) (hok : n≤l ∨ m≤l) : G (finish n) (start m)=false := by
      by_cases h1 : n≤l
      · rw [show finish n=t by simp [finish,h1]]
        by_cases h2 : m≤l
        · exact longest_end_zero hrun hmax (walk_start (hsmall m h2))
        · rw [show start m=h by simp [start,h2]]
          exact crossZero_reverse hn hz0 hh htR
      · have h2 := hok.resolve_left h1
        rw [show finish n=h by simp [finish,h1]]
        exact hz0 h hh (start m) (walk_start (hsmall m h2))
    have hOk (n m : ℕ) (hc : Contains w (run n++[false]++run m)) : n≤l ∨ m≤l := by
      by_contra! h
      exact hav (contains_trans hc (contains_mixed_runs (by omega) (by omega)))
    obtain ⟨n,m,_,_,_,_,hw⟩ := read_by_runs G start finish (fun _=>True) (fun n m=>n≤l ∨ m≤l)
      (fun n _=>hRun n) (fun n m _ _ hok=>hJoin n m hok) w (fun _ _=>trivial) hOk
    exact ⟨start n,finish m,hw⟩

#print axioms crossZero_language
end BinaryTwoBlock
