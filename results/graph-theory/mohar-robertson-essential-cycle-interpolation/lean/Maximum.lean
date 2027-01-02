import Activate
import Interpolate
import Homology
open Relation Finset
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E}
lemma maximal_rotation (g : Rotation G→ℕ) (h : ∃ n,∀ R,g R≤n) :
    ∃ R : Rotation G,∀ S,g S≤g R := by
  classical
  obtain ⟨N,hN⟩ := h
  obtain ⟨R⟩ := rotation_exists G
  let s := (Finset.range (N+1)).filter (fun k=>∃ R,g R=k)
  have hn : s.Nonempty := ⟨g R,by change g R∈(Finset.range (N+1)).filter _; exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hN R)),⟨R,rfl⟩⟩⟩
  have hm := Finset.max'_mem s hn
  obtain ⟨T,eq⟩ := (mem_filter.mp hm).2
  refine ⟨T,fun U=>?_⟩
  rw [eq]
  exact Finset.le_max' s _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hN U)),⟨U,rfl⟩⟩)
lemma genus_max_exists : ∃ R : Rotation G,∀ S : Rotation G,genusD S≤genusD R :=
  maximal_rotation genusD ⟨2+Fintype.card E,fun R=>by unfold genusD; omega⟩

lemma activate_all [Fintype ι] (m : Marks G ι) (T : Layout m) (ht : Good m T.rot)
    (R : Rotation G) :
    ∃ S : Rotation G, Good m S ∧ rnk (B G R)≤rnk (B G S) := by
  classical
  have H (s : Finset ι) : ∃ S : Rotation G, (∀ i∈s,B G S (m.c i)≠0) ∧ rnk (B G R)≤rnk (B G S) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨R,by simp,le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨S,hS,hR⟩ := ih
      by_cases h : B G S (m.c i)=0
      · obtain ⟨Z,hZ⟩ := normalization m S
        obtain ⟨U,hu,hother,hr⟩ := activate_one m Z T i ht (by rwa [hZ])
        refine ⟨U,?_,hR.trans (by rwa [hZ] at hr)⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact hu
        · have ne : j≠i := fun e=>hi (e▸hj)
          rw [hother j ne,hZ]; exact hS j hj
      · refine ⟨S,?_,hR⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact h
        · exact hS j hj
  obtain ⟨S,hS,hR⟩ := H univ
  exact ⟨S,fun i=>hS i (mem_univ i),hR⟩

lemma good_upper [Fintype ι] (m : Marks G ι) (R : Rotation G) (hg : Good m R)
    (rank : ∀ R,rnk (B G R)=2*genusD R)
    {k : ℕ} (hk : genusD R≤k) (poss : ∃ S : Rotation G,k≤genusD S) :
    ∃ S : Rotation G, Good m S ∧ genusD S=k := by
  obtain ⟨Rmax,hmax⟩ := genus_max_exists (G:=G)
  obtain ⟨T,he⟩ := normalization m R
  obtain ⟨U,hu,hr⟩ := activate_all m T (by simpa [Good,he] using hg) Rmax
  rw [rank,rank] at hr
  obtain ⟨S,hs⟩ := poss
  have hm := hmax S
  exact interpolate m R U hg hu genusD rank hk (by omega)

lemma upper_interval {P : Rotation G→Prop} (h : ∃ R,P R)
    (fill : ∀ R, P R → ∀ k,genusD R≤k → (∃ S : Rotation G,k≤genusD S) →
      ∃ S : Rotation G,P S∧genusD S=k) :
    ∃ l u : ℕ, (∃ R : Rotation G,genusD R=u) ∧ (∀ R : Rotation G,genusD R≤u) ∧
       ∀ k : ℕ, (∃ R : Rotation G,P R∧genusD R=k) ↔ l≤k ∧ k≤u := by
  classical
  obtain ⟨R,hR⟩ := h
  have e : ∃ n:ℕ,∃ R : Rotation G,P R∧genusD R=n := ⟨genusD R,R,hR,rfl⟩
  obtain ⟨T,hT,eT⟩ := Nat.find_spec e
  obtain ⟨U,hU⟩ := genus_max_exists (G:=G)
  refine ⟨Nat.find e,genusD U,⟨U,rfl⟩,hU,?_⟩
  intro k
  constructor
  · rintro ⟨Z,hZ,rfl⟩; exact ⟨Nat.find_min' e ⟨Z,hZ,rfl⟩,hU Z⟩
  · intro hk
    exact fill T hT k (by rw [eT]; exact hk.1) ⟨U,hk.2⟩
end
end Interp
