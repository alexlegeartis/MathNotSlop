import Elimination
import Rows
import Prefix

open Finset
open scoped BigOperators
namespace ALS
variable {Ω E V : Type} [Fintype Ω] [DecidableEq E] [DecidableEq V]

/-- At each index y, a lower-rank opposite neighbour i must be disposed of
before meeting y, by an earlier surviving same-colour vertex. This
protected-survival law is derived below from the actual schedule. -/
structure LocalModel (m : ℕ) (E Ω : Type) [DecidableEq E] where
  w : Fin m→Bool
  keys : Keys (Fin m) E
  time : Ω→E→ℕ
  alive : Ω→Finset (Fin m)
  protection : ∀ ω y,
    (∀ i : Fin m, i < y → w i≠w y →
      ∃ a : Fin m, a < i ∧ w a=w y ∧ a∈alive ω ∧
        time ω (keys.key i a)<time ω (keys.key i y)) →
      y∈alive ω

/-- Derive the local protected-survival model inside an arbitrary larger
graph. There is no independence hypothesis on the other blocks. -/
noncomputable def localFromSchedule (m : ℕ) (w : Fin m→Bool) (u : Fin m→V)
    (hu : Function.Injective u) (key : Keys V E) (t : Ω→E→ℕ)
    (s : Finset V) (hs : ∀ i, u i∈s)
    (L : Ω→List (V×V))
    (hord : ∀ ω, (L ω).Pairwise (fun a b=>t ω (key.key a.1 a.2)<t ω (key.key b.1 b.2)))
    (hedge : ∀ ω i j, i<j → w i≠w j → (u i,u j)∈L ω)
    (hloss : ∀ ω e y, e∈L ω → e.2=u y →
      ∃ i : Fin m, i < y ∧ w i≠w y ∧ e.1=u i) :
    LocalModel m E Ω := by
  let k : Keys (Fin m) E :=
    ⟨fun i j=>key.key (u i) (u j),fun a b=>key.symm _ _,
      fun h1 h2 h3 => (key.strict_inj (fun h=>h1 (hu h)) (fun h=>h2 (hu h)) h3).elim
        (fun h=>Or.inl ⟨hu h.1,hu h.2⟩) (fun h=>Or.inr ⟨hu h.1,hu h.2⟩)⟩
  let S : Ω→Finset (Fin m) := fun ω=>univ.filter (fun i=>u i∈run s (L ω))
  refine ⟨w,k,t,S,?_⟩
  intro ω y h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  apply survives_protected (hs y) (fun e=>t ω (key.key e.1 e.2)) (hord ω)
  intro e he hey
  obtain ⟨i,hi,hcolor,hei⟩ := hloss ω e y he hey
  obtain ⟨a,ha,hacol,halive,hclock⟩ := h i hi hcolor
  have hc : w a≠w i := by rw [hacol]; exact Ne.symm hcolor
  refine ⟨(u a,u i),hedge ω a i ha hc,hei.symm,mem_filter.mp halive |>.2,?_⟩
  change t ω (key.key (u a) (u i)) < t ω (key.key e.1 e.2)
  rw [hei,hey,key.symm (u a) (u i)]
  exact hclock

variable {m : ℕ} [NeZero m]

theorem root_alive (G : LocalModel m E Ω) {l c} (h : RunPrefix G.w l c)
    (ω : Ω) {a : Fin m} (ha : a∈roots m l) : a∈G.alive ω := by
  apply G.protection ω a
  intro i hi hcolor
  have hia : i.val<a.val := hi
  have har := mem_roots.mp ha
  have hir : i∈roots m l := mem_roots.mpr (hia.trans har)
  exact (hcolor ((h.2.2.1 i hir).trans (h.2.2.1 a ha).symm)).elim

theorem base_alive (G : LocalModel m E Ω) {l c} (h : RunPrefix G.w l c)
    (ω : Ω) {y : Fin m} (hy : G.w y=c)
    (hb : baseEvent G.keys (G.time ω) (roots m l) (oppIn G.w c 0 y.val) y) :
    y∈G.alive ω := by
  apply G.protection ω y
  intro i hi hcolor
  have hi' : G.w i≠c := by rwa [hy] at hcolor
  have hio : i∈oppIn G.w c 0 y.val := mem_oppIn.mpr ⟨Nat.zero_le _,hi,hi'⟩
  obtain ⟨a,ha,ht⟩ := (rowWin_iff _ _ _ _ _).mp (hb i hio)
  have hal := mem_roots.mp ha
  have hil : l ≤ i.val := by
    by_contra hn
    exact hi' (h.2.2.1 i (mem_roots.mpr (lt_of_not_ge hn)))
  exact ⟨a,hal.trans_le hil,(h.2.2.1 a ha).trans hy.symm,root_alive G h ω ha,ht y (mem_singleton_self _)⟩

theorem return_opponents {w : Fin m→Bool} {l k c} (h : ReturnPrefix w l k c) :
    oppIn w c 0 (l+k) = interval m l (l+k) := by
  ext i
  simp only [mem_oppIn,mem_interval,zero_le,true_and]
  constructor
  · rintro ⟨hi,hc⟩
    refine ⟨?_,hi⟩
    by_contra hn
    exact hc (h.1.2.2.1 i (mem_roots.mpr (lt_of_not_ge hn)))
  · intro hi
    exact ⟨hi.2,h.2.2.2.1 i (mem_interval.mpr hi)⟩

theorem improved_alive (G : LocalModel m E Ω) {l k c} (h : ReturnPrefix G.w l k c)
    (ω : Ω) {y : Fin m} (hy : G.w y=c) (hjy : l+k<y.val)
    (he : jointImproved G.keys (G.time ω) (roots m l) (interval m l (l+k))
      (oppIn G.w c (l+k+1) y.val) (idx m (l+k)) y) :
    y∈G.alive ω := by
  let j := idx m (l+k)
  have jval : j.val=l+k := idx_val h.2.2.1
  have hjc : G.w j=c := h.2.2.2.2
  have hjAlive : j∈G.alive ω := by
    apply base_alive G h.1 ω hjc
    rw [jval,return_opponents h]
    exact he.1
  apply G.protection ω y
  intro i hi hcolor
  have hi' : G.w i≠c := by rwa [hy] at hcolor
  have hio : i∈oppIn G.w c 0 y.val := mem_oppIn.mpr ⟨Nat.zero_le _,hi,hi'⟩
  rw [opp_split_return h hjy] at hio
  rcases mem_union.mp hio with hA|hC
  · obtain ⟨a,ha,ht⟩ := (rowWin_iff _ _ _ _ _).mp (he.2.1 i hA)
    have hil := (mem_interval.mp hA).1
    exact ⟨a,(mem_roots.mp ha).trans_le hil,(h.1.2.2.1 a ha).trans hy.symm,
      root_alive G h.1 ω ha,ht y (mem_singleton_self _)⟩
  · obtain ⟨a,ha,ht⟩ := (rowWin_iff _ _ _ _ _).mp (he.2.2 i hC)
    have hil := (mem_oppIn.mp hC).1
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨j,by change j.val < i.val; rw [jval]; omega,hjc.trans hy.symm,hjAlive,ht y (mem_singleton_self _)⟩
    · exact ⟨a,by change a.val < i.val; have har:=mem_roots.mp ha; omega,
        (h.1.2.2.1 a ha).trans hy.symm,root_alive G h.1 ω ha,ht y (mem_singleton_self _)⟩

end ALS
