import Stage
import Mathlib.Data.List.GetD
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
variable {K : Type*} (f : K→K) (d : ℕ→K)
def leftEnd : ℕ→ℤ := Nat.rec 0 (fun n l=>l-((next (stages f d n) d n).sel:ℤ))
def rightEnd (n : ℕ) : ℤ := leftEnd f d n + ((stages f d n).w.length:ℤ)
lemma left_succ (n : ℕ) : leftEnd f d (n+1)=leftEnd f d n-((next (stages f d n) d n).sel:ℤ) := rfl
lemma left_growth (n : ℕ) : leftEnd f d (n+1)≤leftEnd f d n-1 := by
  rw [left_succ]
  have H := (next (stages f d n) d n).left
  omega
lemma right_growth (n : ℕ) : rightEnd f d n+1≤rightEnd f d (n+1) := by
  unfold rightEnd; rw [left_succ]
  have H := (next (stages f d n) d n).right
  change (next (stages f d n) d n).sel + (stages f d n).w.length + (n+1) ≤ (stages f d (n+1)).w.length at H
  omega
lemma left_bound (n : ℕ) : leftEnd f d n≤-(n:ℤ) := by
  induction n with
  | zero=>simp [leftEnd,rightEnd,stages,firstBlock]
  | succ n ih=>have H:=left_growth f d n; omega
lemma right_bound (n : ℕ) : (n:ℤ)+1≤rightEnd f d n := by
  induction n with
  | zero=>simp [leftEnd,rightEnd,stages,firstBlock]
  | succ n ih=>have H:=right_growth f d n; omega
def inside (n : ℕ) (j : ℤ) := leftEnd f d n≤j ∧ j<rightEnd f d n
lemma inside_succ {n : ℕ} {j : ℤ} (h : inside f d n j) : inside f d (n+1) j := by
  have H:=left_growth f d n; have J:=right_growth f d n
  exact ⟨by have h1:=h.1; omega,by have h2:=h.2; omega⟩
lemma inside_mono {n N : ℕ} (h : n≤N) {j : ℤ} (hj : inside f d n j) : inside f d N j := by
  induction N,h using Nat.le_induction with
  | base=>exact hj
  | succ N h ih=>exact inside_succ f d ih
lemma inside_exists (j : ℤ) : ∃ n, inside f d n j := by
  refine ⟨j.natAbs+1,?_⟩
  have H:=left_bound f d (j.natAbs+1); have J:=right_bound f d (j.natAbs+1)
  exact ⟨by omega,by omega⟩
def offset (n : ℕ) (j : ℤ) : ℕ := (j-leftEnd f d n).toNat
lemma offset_lt {n : ℕ} {j : ℤ} (h : inside f d n j) : offset f d n j < (stages f d n).w.length := by
  have h1:=h.1; have h2:=h.2; unfold rightEnd at h2; unfold offset; omega
lemma offset_add {n : ℕ} {j : ℤ} (h : inside f d n j) : leftEnd f d n+(offset f d n j:ℤ)=j := by
  have h1:=h.1; unfold offset; omega
lemma offset_succ {n : ℕ} {j : ℤ} (h : inside f d n j) :
    offset f d (n+1) j=(next (stages f d n) d n).sel + offset f d n j := by
  have H:=offset_add f d h; have J:=offset_add f d (inside_succ f d h)
  rw [left_succ] at J; omega
lemma inside_index (n : ℕ) {k : ℕ} (hk : k<(stages f d n).w.length) :
    inside f d n (leftEnd f d n+k) := by
  unfold inside rightEnd; exact ⟨by omega,by omega⟩
lemma offset_index (n : ℕ) (k : ℕ) : offset f d n (leftEnd f d n+k)=k := by
  unfold offset; omega
def placed (n : ℕ) (j : ℤ) : A K := (stages f d n).w.getD (offset f d n j) mark
lemma placed_inside {n : ℕ} {j : ℤ} (h : inside f d n j) :
    placed f d n j=(stages f d n).w[offset f d n j]'(offset_lt f d h) :=
  List.getD_eq_getElem _ _ (offset_lt f d h)
lemma placed_succ {n : ℕ} {j : ℤ} (h : inside f d n j) : placed f d (n+1) j=placed f d n j := by
  rw [placed_inside f d (inside_succ f d h),placed_inside f d h]
  have H := copy_get (stage_copy f d n) (offset_lt f d h)
  exact (by simp only [offset_succ f d h]; exact H)
lemma placed_mono {n N : ℕ} (h : n≤N) {j : ℤ} (hj : inside f d n j) : placed f d N j=placed f d n j := by
  induction N,h using Nat.le_induction with
  | base=>rfl
  | succ N h ih=> exact (placed_succ f d (inside_mono f d h hj)).trans ih
/-- The bilateral word obtained from the exhaustion of the integer line. -/
def z (j : ℤ) : A K := by classical exact placed f d ((inside_exists f d j).choose) j
lemma z_eq {n : ℕ} {j : ℤ} (h : inside f d n j) : z f d j=placed f d n j := by
  let N := (inside_exists f d j).choose
  have hN : inside f d N j := (inside_exists f d j).choose_spec
  change placed f d N j=placed f d n j
  rcases le_total n N with h1|h1
  · exact placed_mono f d h1 h
  · exact (placed_mono f d h1 hN).symm
/-- Occurrence in a (possibly limiting) bilateral word, with integer start. -/
def Occurs (w : Word K) (y : ℤ→A K) (j : ℤ) : Prop :=
  ∀ k (hk : k<w.length), y (j+k)=w[k]
lemma stage_occurs (n : ℕ) : Occurs (stages f d n).w (z f d) (leftEnd f d n) := by
  intro k hk
  rw [z_eq f d (inside_index f d n hk),placed_inside f d (inside_index f d n hk)]
  simp only [offset_index]
lemma occurs_copy {w v : Word K} {y : ℤ→A K} {h : ℤ} {j : ℕ} (hv : Occurs v y h) (hw : Copy w v j) :
    Occurs w y (h+j) := by
  intro k hk
  have H:=hw.1
  rw [add_assoc, ← Int.natCast_add] -- normalized below if needed
  exact (hv (j+k) (by omega)).trans (copy_get hw hk)
lemma z_mark : z f d 0=mark := by
  have H := stage_occurs f d 0 0 (by simp [stages,firstBlock])
  simpa [leftEnd,stages,firstBlock] using H
lemma z_allowed (j : ℤ) : allowed f (z f d j) (z f d (j+1)) := by
  obtain ⟨n,hn⟩ := inside_exists f d j
  obtain ⟨m,hm⟩ := inside_exists f d (j+1)
  let N := max n m
  have h1 : inside f d N j := inside_mono f d (le_max_left n m) hn
  have h2 : inside f d N (j+1) := inside_mono f d (le_max_right n m) hm
  have e : offset f d N (j+1)=offset f d N j+1 := by
    have H:=offset_add f d h1; have J:=offset_add f d h2; omega
  rw [z_eq f d h1,z_eq f d h2,placed_inside f d h1,placed_inside f d h2]
  have H := (List.isChain_iff_getElem.mp (stages f d N).chain) (offset f d N j) (by rw [← e]; exact offset_lt f d h2)
  simpa only [e] using H
lemma z_sample (n j : ℕ) (hj : j<n+1) : ∃ h : ℤ, Occurs (segment f (d j) (2*n+1)) (z f d) h := by
  obtain ⟨p,hp⟩ := (next (stages f d n) d n).sample j hj
  exact ⟨leftEnd f d (n+1)+p,occurs_copy (stage_occurs f d (n+1)) hp⟩
end
end FGP
