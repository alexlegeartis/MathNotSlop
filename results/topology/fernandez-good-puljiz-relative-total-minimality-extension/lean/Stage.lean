import Words
open Set TopologicalSpace Topology Function
namespace FGP
variable {K : Type*} {f : K→K} {W : Block f}
def padLen (L M a : ℕ) := if L%M≤a then a-L%M else M+a-L%M
lemma pad_res (L M a : ℕ) (hM : 0<M) (ha : a<M) : (L+padLen L M a)%M=a := by
  have hr : L%M<M := Nat.mod_lt _ hM
  unfold padLen; split
  · rename_i h
    have H : a-L%M<M := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt H,show L%M+(a-L%M)=a by omega,Nat.mod_eq_of_lt ha]
  · rename_i h
    have H : M+a-L%M<M := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt H,show L%M+(M+a-L%M)=M+a by omega]
    simpa [Nat.add_mod,Nat.mod_eq_of_lt ha]
/-- Adjoin the initial n dense-sample orbit segments. -/
def samples (U : Builder W) (d : ℕ→K) (len : ℕ) : ℕ→Builder W :=
  Nat.rec U (fun j V=>V.extend (d j) len)
lemma samples_keep (U : Builder W) (d : ℕ→K) (len n : ℕ) : Copy U.b.w (samples U d len n).b.w 0 := by
  induction n with
  | zero => exact copy_refl _
  | succ n ih => simpa [samples] using copy_trans ih ((samples U d len n).old (d n) len)
lemma samples_hit (U : Builder W) (d : ℕ→K) (len n j : ℕ) (hj : j<n) :
    ∃ p, Copy (segment f (d j) len) (samples U d len n).b.w p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j=n
    · subst j; exact ⟨(samples U d len n).b.w.length,(samples U d len n).gap (d n) len⟩
    · obtain ⟨p,hp⟩ := ih (by omega)
      exact ⟨p,by simpa [samples] using copy_trans hp ((samples U d len n).old (d n) len)⟩
def residues (U : Builder W) (x : K) (M : ℕ) : ℕ→Builder W :=
  Nat.rec U (fun a V=>V.extend x (padLen V.b.w.length M a))
lemma residues_keep (U : Builder W) (x : K) (M n : ℕ) : Copy U.b.w (residues U x M n).b.w 0 := by
  induction n with
  | zero => exact copy_refl _
  | succ n ih => simpa [residues] using copy_trans ih ((residues U x M n).old x (padLen (residues U x M n).b.w.length M n))
lemma residues_hit (U : Builder W) (x : K) (M n a : ℕ) (hn : n≤M) (ha : a<n) :
    ∃ p, Copy W.w (residues U x M n).b.w p ∧ p%M=a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a=n
    · subst a
      let V := residues U x M n
      exact ⟨V.b.w.length+padLen V.b.w.length M n,V.new x _,pad_res _ _ _ (by omega) (by omega)⟩
    · obtain ⟨p,hp,hm⟩ := ih (by omega) (by omega)
      exact ⟨p,by simpa [residues] using copy_trans hp ((residues U x M n).old x (padLen (residues U x M n).b.w.length M n)),hm⟩
def modulus (n : ℕ) : ℕ := (n+1).factorial
lemma modulus_pos n : 0<modulus n := Nat.factorial_pos _
lemma modulus_dvd {m n : ℕ} (hm : 0<m) (hn : m≤n+1) : m∣modulus n := Nat.dvd_factorial hm hn
structure Next (W : Block f) (d : ℕ→K) (n : ℕ) where
  U : Builder W
  sel : ℕ
  placed : Copy W.w U.b.w sel
  left : n+1≤sel
  right : sel+W.w.length+(n+1)≤U.b.w.length
  sample : ∀ j, j<n+1 → ∃ p, Copy (segment f (d j) (2*n+1)) U.b.w p
  allRes : ∀ a, a<modulus n → ∃ p, Copy W.w U.b.w p ∧ p%modulus n=a
/-- Put a distinguished copy well inside the successor word; append sample
segments and copies at every residue. -/
def next (W : Block f) (d : ℕ→K) (n : ℕ) : Next W d n := by
  let U1 := (Builder.init W).extend (d 0) (n+1)
  let U2 := U1.extend (d 0) (n+1)
  let U3 := samples U2 d (2*n+1) (n+1)
  let U4 := residues U3 (d 0) (modulus n) (modulus n)
  have keep12 : Copy U1.b.w U2.b.w 0 := U1.old _ _
  have keep23 : Copy U2.b.w U3.b.w 0 := samples_keep _ _ _ _
  have keep34 : Copy U3.b.w U4.b.w 0 := residues_keep _ _ _ _
  have keep : Copy U1.b.w U4.b.w 0 := by
    simpa using copy_trans keep12 (by simpa using copy_trans keep23 keep34)
  let sel := W.w.length+(n+1)
  have H : Copy W.w U1.b.w sel := (Builder.init W).new _ _
  refine ⟨U4,sel,by simpa using copy_trans H keep,by dsimp [sel]; omega,?_,?_,?_⟩
  · have H1 := H.1
    have H2 : U1.b.w.length+(n+1)+W.w.length=U2.b.w.length := (Builder.extend_len _ _ _).symm
    have H3 := keep23.1; have H4 := keep34.1
    omega
  · intro j hj
    obtain ⟨p,hp⟩ := samples_hit U2 d (2*n+1) (n+1) j hj
    exact ⟨p,by simpa using copy_trans hp keep34⟩
  · exact fun a ha=>residues_hit U3 (d 0) (modulus n) (modulus n) a le_rfl ha
def stages (f : K→K) (d : ℕ→K) : ℕ → Block f := Nat.rec (firstBlock f) (fun n W=>(next W d n).U.b)
lemma stage_copy (f : K→K) (d : ℕ→K) (n : ℕ) : Copy (stages f d n).w (stages f d (n+1)).w (next (stages f d n) d n).sel :=
  (next (stages f d n) d n).placed
lemma stage_origin (f : K→K) (d : ℕ→K) (n j : ℕ) (h : (stages f d (n+1)).w[j]?=some mark) :
    ∃ p, Copy (stages f d n).w (stages f d (n+1)).w p ∧ p≤j ∧ j<p+(stages f d n).w.length :=
  (next (stages f d n) d n).U.origins j h
end FGP
