import Model
import Rank
open Relation
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E}
structure Marks (G : Graph V E) (ι : Type*) [DecidableEq ι] where
  c : ι → Cyc G
  owner : V → Option ι
  a : V → Dart E
  b : V → Dart E
  distinct : ∀ v i, owner v=some i → a v≠b v
  av : ∀ v i, owner v=some i → G.atv (a v)=v
  bv : ∀ v i, owner v=some i → G.atv (b v)=v
  eval : ∀ d i, ell G d (c i) = if owner (G.atv d)=some i ∧ (d=a (G.atv d) ∨ d=b (G.atv d)) then 1 else 0

def Good (m : Marks G ι) (R : Rotation G) : Prop := ∀ i, B G R (m.c i)≠0
def Step (m : Marks G ι) (R S : Rotation G) : Prop :=
  Good m R ∧ Good m S ∧ ∃ u v : Cyc G→ₗ[K] K, B G S=B G R+wedge u v
abbrev Path (m : Marks G ι) := ReflTransGen (Step m)
lemma step_of_same {m : Marks G ι} {R S : Rotation G} (h : Good m R)
    (e : B G S=B G R) : Step m R S := by
  refine ⟨h,by simpa [Good,e] using h,0,0,?_⟩
  rw [e]; ext x y; simp

lemma eval_off (m : Marks G ι) {v : V} {d : Dart E}
    (hd : G.atv d=v) (h : m.owner v=none ∨ (d≠m.a v ∧ d≠m.b v)) (i : ι) :
    ell G d (m.c i)=0 := by
  rw [m.eval,hd]
  rcases h with h|h
  · simp [h]
  · simp [h.1,h.2]
lemma eval_other (m : Marks G ι) {v : V} {d : Dart E} {i j : ι} (hd : G.atv d=v)
    (hv : m.owner v=some i) (hij : j≠i) : ell G d (m.c j)=0 := by
  rw [m.eval,hd,hv]; simp [Ne.symm hij]
lemma eval_a (m : Marks G ι) {v : V} {i : ι} (hv : m.owner v=some i) :
    ell G (m.a v) (m.c i)=1 := by rw [m.eval,m.av v i hv,hv]; simp
lemma eval_b (m : Marks G ι) {v : V} {i : ι} (hv : m.owner v=some i) :
    ell G (m.b v) (m.c i)=1 := by rw [m.eval,m.bv v i hv,hv]; simp

lemma edit_perm_valid {R : Rotation G} {v : V} {L : List (Dart E)} (h : (R.lists v).Perm L) :
    Valid G v L := valid_perm (R.valid v) h
lemma edit_same (R : Rotation G) (v : V) : edit R v (R.lists v) (R.valid v)=R := by
  apply rotation_ext; funext w
  by_cases h : w=v
  · subst w; simp
  · exact edit_else R v w _ _ h
lemma edit_edit (R : Rotation G) (v : V) (L M : List (Dart E))
    (hL : Valid G v L) (hM : Valid G v M) :
    edit (edit R v L hL) v M hM=edit R v M hM := by
  apply rotation_ext; funext w
  by_cases h : w=v
  · subst w; simp
  · rw [edit_else _ v w _ _ h,edit_else _ v w _ _ h,edit_else _ v w _ _ h]
lemma form_edit_diff {R : Rotation G} {v : V} {L M : List (Dart E)}
    (hL : Valid G v L) (hM : Valid G v M) {C : Pairing (Cyc G)}
    (e : localQ (ell G) M=localQ (ell G) L+C) :
    B G (edit R v M hM)=B G (edit R v L hL)+C := by
  rw [B_edit,B_edit,e]
  abel
lemma swap_form {R : Rotation G} {v : V} (P L : List (Dart E)) (a b : Dart E)
    (hL : Valid G v (P++a::b::L)) (hM : Valid G v (P++b::a::L)) :
    B G (edit R v (P++b::a::L) hM)=B G (edit R v (P++a::b::L) hL)+wedge (ell G a) (ell G b) := by
  apply form_edit_diff hL hM
  rw [local_swap]
  simp [wedge,outer,add_assoc]
lemma safe_swap (m : Marks G ι) {R : Rotation G} {v : V} (P L : List (Dart E)) (a b : Dart E)
    (hL : Valid G v (P++a::b::L)) (hM : Valid G v (P++b::a::L))
    (hg : Good m (edit R v (P++a::b::L) hL))
    (hs : ∀ i, ell G a (m.c i)=0 ∧ ell G b (m.c i)=0) :
    Step m (edit R v (P++a::b::L) hL) (edit R v (P++b::a::L) hM) := by
  have H := swap_form (R:=R) P L a b hL hM
  refine ⟨hg,?_,_,_,H⟩
  intro i
  have e : B G (edit R v (P++b::a::L) hM) (m.c i)=B G (edit R v (P++a::b::L) hL) (m.c i) := by
    ext y; simp [H,(hs i).1,(hs i).2]
  rw [e]; exact hg i
lemma path_good {m : Marks G ι} {R S : Rotation G} (h : Path m R S) (hg : Good m R) :
    Good m S := by
  induction h with
  | refl => exact hg
  | tail _ h => exact h.2.1
lemma safe_perm (m : Marks G ι) (R : Rotation G) (v : V) {L M : List (Dart E)}
    (p : L.Perm M) (P Q : List (Dart E)) (hL : Valid G v (P++L++Q))
    (hM : Valid G v (P++M++Q))
    (hg : Good m (edit R v (P++L++Q) hL))
    (hs : ∀ d∈L, ∀ i, ell G d (m.c i)=0) :
    Path m (edit R v (P++L++Q) hL) (edit R v (P++M++Q) hM) := by
  induction p generalizing P with
  | nil => exact ReflTransGen.refl
  | @cons a L M p ih =>
    have H := ih (P++[a]) (by simpa [List.append_assoc] using hL)
      (by simpa [List.append_assoc] using hM) (by simpa [List.append_assoc] using hg)
      (fun d hd i=>hs d (by simp [hd]) i)
    simpa [List.append_assoc] using H
  | swap a b L =>
    apply ReflTransGen.single
    have H := safe_swap m (R:=R) (v:=v) P (L++Q) b a
      (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hM)
      (by simpa [List.append_assoc] using hg) (fun i=>⟨hs b (by simp) i,hs a (by simp) i⟩)
    simpa [List.append_assoc] using H
  | @trans A C D p q ih ih' =>
    have hC : Valid G v (P++C++Q) := valid_perm hL ((p.append_left P).append_right Q)
    have H := ih P hL hC hg hs
    have good := path_good H hg
    exact H.trans (ih' P hC hM good (fun d hd i=>hs d (p.mem_iff.mpr hd) i))
lemma path_rank_interval {m : Marks G ι} {R S : Rotation G}
    (h : Path m R S) (hg : Good m R) (g : Rotation G → ℕ)
    (hr : ∀ R, rnk (B G R)=2*g R) {k : ℕ} (h1 : g R≤k) (h2 : k≤g S) :
    ∃ T : Rotation G, Good m T ∧ g T=k := by
  induction h with
  | refl => exact ⟨R,hg,by omega⟩
  | @tail T S h step ih =>
    by_cases H : k≤g T
    · exact ih H
    · obtain ⟨u,v,hh⟩ := step.2.2
      have z := (rank_step hh).1
      rw [hr,hr] at z
      exact ⟨S,step.2.1,by omega⟩

end
end Interp
