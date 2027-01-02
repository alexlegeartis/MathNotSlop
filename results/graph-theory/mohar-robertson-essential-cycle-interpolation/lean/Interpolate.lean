import Flip
import Schedule
open Relation Finset
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)

lemma right_member (Z : Layout m) {i : ι} {d : Dart E} :
    d∈rightSet m Z i  →  m.owner (G.atv d)=some i ∧ d≠m.a (G.atv d) ∧ d≠m.b (G.atv d) := by
  intro hd
  obtain ⟨h,hh⟩ : m.owner (G.atv d)=some i ∧ d∈Z.right (G.atv d) := by simpa [rightSet] using hd
  exact ⟨h,off_right_not_ab m Z h hh⟩
lemma mismatch_selection (Z T : Layout m) (i : ι) {S : Finset (Dart E)} (h : S⊆mismatches m Z T i) :
    Selection m S i := by
  intro d hd
  rcases (mem_mismatch m Z T i d).mp (h hd) with h|h
  · exact right_member m Z h.1
  · exact right_member m T h.1
lemma mismatch_flip (Z T : Layout m) (i : ι) {S : Finset (Dart E)}
    (h : S⊆mismatches m Z T i) :
    mismatches m (flipped m Z S (mismatch_selection m Z T i h)) T i=mismatches m Z T i\S := by
  ext d
  have H : d∈S → d∈mismatches m Z T i  := fun hd => h hd
  simp only [mismatches,flipped_set,mem_union,mem_sdiff] at H ⊢
  by_cases a : d∈rightSet m Z i <;> by_cases b : d∈rightSet m T i <;> by_cases c : d∈S <;>
    simp_all
lemma mismatch_empty_iff (Z T : Layout m) (i : ι) :
    mismatches m Z T i=∅ ↔ rightSet m Z i=rightSet m T i := by
  constructor
  · intro h
    ext d
    by_cases hz:d∈rightSet m Z i <;> by_cases ht:d∈rightSet m T i
    · simp [hz,ht]
    · exfalso
      have H : d∈mismatches m Z T i := by simp [mismatches,hz,ht]
      rw [h] at H
      exact Finset.notMem_empty d H
    · exfalso
      have H : d∈mismatches m Z T i := by simp [mismatches,hz,ht]
      rw [h] at H
      exact Finset.notMem_empty d H
    · simp [hz,ht]
  · intro h; simp [mismatches,h]

lemma match_mark (Z T : Layout m) (i : ι) (hg : Good m Z.rot) (ht : Good m T.rot) :
    ∃ W : Layout m, Path m Z.rot W.rot ∧ rightSet m W i=rightSet m T i ∧
      ∀ j, j≠i → rightSet m W j=rightSet m Z j := by
  let P := fun (S : Finset (Dart E)) (r : Cyc G →ₗ[K] K) =>
    ∀ A : Layout m, Good m A.rot  →  mismatches m A T i=S  →  B G A.rot (m.c i)=r  → 
      ∃ W : Layout m, Path m A.rot W.rot ∧ rightSet m W i=rightSet m T i ∧
        ∀ j, j≠i → rightSet m W j=rightSet m A j
  have done : ∀ r, r≠0  →  P ∅ r := by
    intro r hr A ha hS hr'
    exact ⟨A,ReflTransGen.refl,(mismatch_empty_iff m A T i).mp hS,fun j _=>rfl⟩
  have single : ∀ (S : Finset (Dart E)) r d, d∈S → r≠0 → r+ell G d≠0 → P (S.erase d) (r+ell G d) → P S r := by
    intro S r d hd hr hn ih A ha hS hr'
    let s : Finset (Dart E) := {d}
    have sub : s⊆mismatches m A T i := by rw [hS]; exact singleton_subset_iff.mpr hd
    let hs := mismatch_selection m A T i sub
    let A' := flipped m A s hs
    have H : Path m A.rot A'.rot := flip_path m A s hs (ell G d)
      (by intro a h; simp only [s,mem_singleton] at h; rw [h]) ha (by simpa [s,hr'] using hn)
    have E : mismatches m A' T i=S.erase d := by
      change mismatches m (flipped m A s hs) T i=_
      rw [mismatch_flip m A T i sub,hS]
      ext e; simp [s, and_comm]
    have R : B G A'.rot (m.c i)=r+ell G d := by simp [A',flipped_row,hr',s]
    obtain ⟨W,hW,hm,ho⟩ := ih A' (path_good H ha) E R
    exact ⟨W,H.trans hW,hm,fun j hj=>(ho j hj).trans (flipped_other m A s hs hj)⟩
  have pair : ∀ (S : Finset (Dart E)) r d e, d∈S → e∈S → d≠e → r≠0 → ell G d=r → ell G e=r → 
       P ((S.erase d).erase e) r → P S r := by
    intro S r d e hd he hne hr hw1 hw2 ih A ha hS hr'
    let s : Finset (Dart E) := {d,e}
    have sub : s⊆mismatches m A T i := by
      rw [hS]
      intro a h; simp only [s,mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> assumption
    let hs := mismatch_selection m A T i sub
    have Hsum : ∑ a∈s,ell G a=0 := by
      rw [show s=insert d {e} from rfl,Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hw1,hw2,two_cancel]
    let A' := flipped m A s hs
    have H : Path m A.rot A'.rot := flip_path m A s hs r
      (by intro a h; simp only [s,mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> assumption)
      ha (by rwa [Hsum,add_zero,hr'])
    have E : mismatches m A' T i=(S.erase d).erase e := by
      change mismatches m (flipped m A s hs) T i=_
      rw [mismatch_flip m A T i sub,hS]
      ext a; simp [s, and_assoc,and_left_comm,and_comm]
    have R : B G A'.rot (m.c i)=r := by rw [show A'=flipped m A s hs from rfl,flipped_row,hr',Hsum,add_zero]
    obtain ⟨W,hW,hm,ho⟩ := ih A' (path_good H ha) E R
    exact ⟨W,H.trans hW,hm,fun j hj=>(ho j hj).trans (flipped_other m A s hs hj)⟩
  have H := schedule (ell G) P done single pair (mismatches m Z T i) (B G Z.rot (m.c i))
    (hg i) (by rw [row_difference]; exact ht i)
  exact H Z hg rfl rfl

lemma side_perm_of_sets (Z T : Layout m) (h : ∀ i,rightSet m Z i=rightSet m T i) :
    (∀ v,(Z.left v).Perm (T.left v)) ∧ (∀ v,(Z.right v).Perm (T.right v)) := by
  have hr (v : V) (d : Dart E) : d∈Z.right v ↔ d∈T.right v := by
    cases hv : m.owner v with
    | none => simp [Z.empty_right v hv,T.empty_right v hv]
    | some i =>
      by_cases hd:G.atv d=v
      · have H := congrArg (fun s:Finset (Dart E)=>d∈s) (h i)
        simpa [rightSet,hd,hv] using H
      · exact ⟨fun hz=>False.elim (hd (layout_right m Z hz)),
          fun ht=>False.elim (hd (layout_right m T ht))⟩
  refine ⟨?_,fun v=>(List.perm_ext_iff_of_nodup (right_nodup m Z v) (right_nodup m T v)).mpr (hr v)⟩
  intro v
  apply (List.perm_ext_iff_of_nodup (left_nodup m Z v) (left_nodup m T v)).mpr
  intro d
  cases hv : m.owner v with
  | none =>
    have H1 := (Z.valid v).2 d
    have H2 := (T.valid v).2 d
    simpa [assembled,hv] using H1.trans H2.symm
  | some i =>
    constructor <;> intro hd
    · obtain ⟨ha,hb⟩ := off_left_not_ab m Z hv hd
      rcases side_cover m T hv (layout_left m Z hd) ha hb with H|H
      · exact H
      · exact False.elim (disjoint_sides m Z v hd ((hr v d).mpr H))
    · obtain ⟨ha,hb⟩ := off_left_not_ab m T hv hd
      rcases side_cover m Z hv (layout_left m T hd) ha hb with H|H
      · exact H
      · exact False.elim (disjoint_sides m T v hd ((hr v d).mp H))

lemma connect_layout [Fintype ι] (Z T : Layout m) (hg : Good m Z.rot) (ht : Good m T.rot) :
    Path m Z.rot T.rot := by
  classical
  have H (s : Finset ι) : ∃ W : Layout m, Path m Z.rot W.rot ∧
      ∀ i∈s,rightSet m W i=rightSet m T i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Z,ReflTransGen.refl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨W,hw,h⟩ := ih
      obtain ⟨W',hw',h1,h2⟩ := match_mark m W T i (path_good hw hg) ht
      refine ⟨W',hw.trans hw',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h1
      · exact (h2 j (fun e=>hi (e▸hj))).trans (h j hj)
  obtain ⟨W,hw,h⟩ := H Finset.univ
  obtain ⟨hL,hR⟩ := side_perm_of_sets m W T (fun i=>h i (mem_univ i))
  exact hw.trans (same_sides m W T (path_good hw hg) hL hR)
lemma connect_good [Fintype ι] (R S : Rotation G) (hg : Good m R) (hs : Good m S) :
    Path m R S := by
  obtain ⟨Z,ez⟩ := normalization m R
  obtain ⟨T,et⟩ := normalization m S
  have a : Step m R Z.rot := step_of_same hg ez
  have b : Step m T.rot S := step_of_same (by simpa [Good,et] using hs) et.symm
  exact (ReflTransGen.single a).trans ((connect_layout m Z T a.2.1 b.1).tail b)
lemma interpolate [Fintype ι] (R S : Rotation G) (hg : Good m R) (hs : Good m S)
    (g : Rotation G → ℕ) (hr : ∀ R,rnk (B G R)=2*g R) {k : ℕ} (h1 : g R≤k) (h2 : k≤g S) :
    ∃ T : Rotation G, Good m T ∧ g T=k :=
  path_rank_interval (connect_good m R S hg hs) hg g hr h1 h2
end
end Interp
