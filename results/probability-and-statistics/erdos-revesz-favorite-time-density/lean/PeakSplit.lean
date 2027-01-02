import Profile
namespace ER
def peak0 {I : Type*} (v : I → ℕ) (h : ℕ) := ∀ i, v i < h
def peak1 {I : Type*} (v : I → ℕ) (h : ℕ) :=
  (∀ i, v i ≤ h) ∧ ∃ i, v i = h ∧ ∀ j, v j = h → j = i
def peak {I : Type*} (v : I → ℕ) (h : ℕ) (p : Bool) :=
  if p then peak1 v h else peak0 v h
def A (w : ℕ → ℕ) (h : ℕ) (p : Bool) := peak (fun i => w i + w (i+1)) h p
def B (w : ℕ → ℕ) (x h : ℕ) (p : Bool) :=
  peak (fun i : Fin x => w i.val + w (i.val+1) + 1) h p
def aLeft (w : ℕ → ℕ) (x h : ℕ) (p : Bool) := A (fun i => w (x+i)) h p

lemma peak_split {f : Path} {s : Stack} (hf : follows f s)
    (hz : f 0 = 0) (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1)
    {x t h : ℕ} (ht : f t = (x:ℤ)) (H : two f (t+1) x h) :
    let R := rc s x (h-1-leftK s x h)
    let L := lc s x (leftK s x h)
    (A R h true ∧ B L x h false ∧ aLeft L x h false) ∨
    (A R h false ∧ B L x h true ∧ aLeft L x h false) ∨
    (A R h false ∧ B L x h false ∧ aLeft L x h true) := by
  intro R L
  obtain ⟨hh,hh',y,hy,ey,uniq⟩ := H
  let V := occ f (t+1)
  have bound : ∀ z, V z ≤ h := fun z => (occ_le_height f (t+1) z).trans_eq hh'
  have lo : ∀ z, z ≠ (x:ℤ) → z ≠ y → V z < h := by
    intro z h1 h2
    exact (bound z).lt_of_ne (fun e => (uniq z e).elim h1 h2)
  have one : ∀ {I : Type} (g : I → ℤ), Function.Injective g →
      (∀ i, g i ≠ (x:ℤ)) → (∃ i, g i = y) → peak1 (fun i => V (g i)) h := by
    rintro I g inj hx ⟨i,hi⟩
    refine ⟨fun j => bound _,i,by change V (g i) = h; rw [hi]; exact ey,?_⟩
    intro j hj
    exact inj (((uniq _ hj).resolve_left (hx j)).trans hi.symm)
  have er : (fun i => R i + R (i+1)) = (fun i : ℕ => V ((x:ℤ)+1+i)) :=
    funext fun i => (right_profile hf hz hs ht hh i).symm
  have em : (fun i : Fin x => L i.val + L (i.val+1) + 1) =
      (fun i : Fin x => V ((x:ℤ)-1-i.val)) := by
    funext i
    exact (by simpa only [if_pos i.isLt] using (left_profile hf hz hs ht hh i.val).symm)
  have el : (fun i : ℕ => L (x+i) + L (x+(i+1))) =
      (fun i : ℕ => V ((x:ℤ)-1-↑(x+i))) := by
    funext i
    simpa only [if_neg (show ¬x+i<x by omega),Nat.add_zero,Nat.add_assoc] using
      (left_profile hf hz hs ht hh (x+i)).symm
  unfold aLeft A B
  rw [er,em,el]
  simp only [peak,if_true,Bool.false_eq_true,if_false]
  by_cases r : (x:ℤ) < y
  · left
    refine ⟨one (fun i : ℕ => (x:ℤ)+1+i) (by intro i j h; change (x:ℤ)+1+i=(x:ℤ)+1+j at h; omega) (by intro i; omega) ⟨(y-x-1).toNat,by omega⟩,
      fun i => lo _ (by omega) (by omega),fun i => lo _ (by omega) (by omega)⟩
  right
  by_cases m : 0 ≤ y
  · left
    refine ⟨fun i => lo _ (by omega) (by omega),?_,fun i => lo _ (by omega) (by omega)⟩
    apply one
    · intro i j e; change (x:ℤ)-1-(i.val:ℤ)=(x:ℤ)-1-(j.val:ℤ) at e; apply Fin.ext; omega
    · intro i; omega
    · exact ⟨⟨((x:ℤ)-1-y).toNat,by omega⟩,by simp; omega⟩
  · right
    refine ⟨fun i => lo _ (by omega) (by omega),fun i => lo _ (by omega) (by omega),?_⟩
    apply one
    · intro i j e; change (x:ℤ)-1-↑(x+i)=(x:ℤ)-1-↑(x+j) at e; omega
    · intro i; omega
    · exact ⟨(-1-y).toNat,by omega⟩
end ER
