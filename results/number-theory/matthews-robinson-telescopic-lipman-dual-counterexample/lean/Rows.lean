import Checker
import Initial
import Lipman
import Sums
import Cert00
import Cert03
import Cert06
import Cert09
import Cert12
import Cert15

namespace MR
open Set
open scoped BigOperators
noncomputable section

/-- All 17 transitions are kernel-certified. -/
lemma checked_transition (i:ℕ) (hi:i<17) : checkRow i=true:=by
  have E:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16:=by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check00
  · exact check01
  · exact check02
  · exact check03
  · exact check04
  · exact check05
  · exact check06
  · exact check07
  · exact check08
  · exact check09
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16

lemma step_row (i:ℕ) (hi:i<17) : ∀ r:R,step (row i) r=row (i+1) r:=
  checkRow_sound i (checked_transition i hi)

theorem iter_repr (i:ℕ) (hi:i≤17) : Repr (Biter S i) (row i):=by
  induction i with
  | zero=>exact initial_repr
  | succ i ih=>exact repr_B_step (ih (by omega)) (step_row i (by omega))

theorem B17_mem49 : 49∈Biter S 17:=
  (iter_repr 17 (by decide) 49).mpr witness49

theorem gaps_exact (i:ℕ) (hi:i≤17) :
    gapCount (Biter S i) = expected[i]! := by
  rw [gapCount_height (iter_repr i hi)]
  have E:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17:=by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum00
  · exact sum01
  · exact sum02
  · exact sum03
  · exact sum04
  · exact sum05
  · exact sum06
  · exact sum07
  · exact sum08
  · exact sum09
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17

theorem Biter_contains_S (i:ℕ) : S≤Biter S i:=by
  induction i with
  | zero=>exact le_rfl
  | succ i ih=>exact le_trans ih (included_dual _)

theorem Biter_numerical (i:ℕ) : Numerical (Biter S i):=by
  obtain ⟨c,hc⟩:=S_numerical
  exact ⟨c,fun n hn=>Biter_contains_S i (hc n hn)⟩

/-- The source's literal finite-complement definition. -/
lemma numerical_finite_complement {T:AddSubmonoid ℕ} (H:Numerical T) :
    Set.Finite {n:ℕ | n∉T}:=by
  obtain ⟨c,hc⟩:=H
  apply (Set.finite_range (fun i:Fin c=>i.val)).subset
  intro n hn
  change n∉T at hn
  have E:n<c:=by
    by_contra h
    exact hn (hc n (by omega))
  exact ⟨⟨n,E⟩,rfl⟩

theorem S_finite_complement : Set.Finite {n:ℕ | n∉S}:=
  numerical_finite_complement S_numerical

theorem Biter_finite_complement (i:ℕ) : Set.Finite {n:ℕ | n∉Biter S i}:=
  numerical_finite_complement (Biter_numerical i)

/-- A positive element can be written as a positive generator plus
another element, so it suffices to test the positive generating set. -/
lemma positive_decomposition {G:Set ℕ} (_hG:∀ g∈G,0<g)
    (t:ℕ) (ht:t∈gen G) (hp:0<t) :
    ∃ g∈G,∃ v∈gen G,t=g+v:=by
  induction ht using AddSubmonoid.closure_induction with
  | mem x hx=>exact ⟨x,hx,0,(gen G).zero_mem,by simp⟩
  | zero=>omega
  | add x y hx hy ihx ihy=>
    by_cases h:0<x
    · obtain ⟨g,hg,v,hv,he⟩:=ihx h
      exact ⟨g,hg,v+y,(gen G).add_mem hv hy,by omega⟩
    · obtain ⟨g,hg,v,hv,he⟩:=ihy (by omega)
      exact ⟨g,hg,x+v,(gen G).add_mem hx hv,by omega⟩

lemma dual_gen_iff {G:Set ℕ} (hG:∀ g∈G,0<g) (n:ℕ) :
    n∈dual (gen G) ↔ ∀ g∈G,n+g∈gen G:=by
  constructor
  · intro hn g hg
    exact hn g (mem_generators hg) (hG g hg)
  · intro hn t ht hp
    obtain ⟨g,hg,v,hv,he⟩:=positive_decomposition hG t ht hp
    rw [he,←Nat.add_assoc]
    exact (gen G).add_mem (hn g hg) hv

end
end MR
