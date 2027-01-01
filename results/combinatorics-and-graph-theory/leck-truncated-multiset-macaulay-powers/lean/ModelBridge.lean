import Model
namespace Leck
noncomputable section
variable {m n k : ℕ}

/-- The source's single factor, with the entire principal filter of the
all-ones vector removed, not merely the top element. -/
abbrev Block (n k : ℕ) := {f : Fin n→Fin (k+1) // ∃ i : Fin n,(f i).val=0}
def pointProduct : Pt m n k ≃ (Fin m→Block n k) where
  toFun x j := ⟨fun i => x.1 (j,i),x.2 j⟩
  invFun b := ⟨fun c => (b c.1).1 c.2,fun j => (b j).2⟩
  left_inv x := pt_ext (fun _ => rfl)
  right_inv b := by funext j; exact Subtype.ext rfl

lemma pointProduct_order (x y : Pt m n k) :
    leP x y ↔ ∀ (j : Fin m) (i : Fin n),
      ((pointProduct x j).1 i).val≤((pointProduct y j).1 i).val := by
  constructor
  · intro h j i; exact h (j,i)
  · intro h c; exact h c.1 c.2

/-- Covering is exactly a one-unit rank jump for the actual poset order. -/
def Covers (x y : Pt m n k) : Prop :=
  leP x y ∧ x≠y ∧ ¬ ∃ z, leP x z ∧ leP z y ∧ x≠z ∧ z≠y

lemma cover_iff (x y : Pt m n k) : Covers x y ↔ leP x y ∧ rk y=rk x+1 := by
  constructor
  · rintro ⟨hxy,hne,hcov⟩
    refine ⟨hxy,?_⟩
    have hm := rk_mono hxy
    have hlt : rk x<rk y := by
      by_contra hn
      exact hne (rk_equal hxy (by omega))
    by_contra hnot
    have hgap : rk x≤rk y-1 := by omega
    obtain ⟨z,hz,hxz,hzy⟩ := (point_ranked (m:=m) (n:=n) (k:=k)).2.2.2
      hxy hgap (show rk y=(rk y-1)+1 by omega)
    have h₁ : x≠z := by intro h; rw [← h] at hz; omega
    have h₂ : z≠y := by intro h; rw [h] at hz; omega
    exact hcov ⟨z,hxz,hzy,h₁,h₂⟩
  · rintro ⟨hxy,hr⟩
    refine ⟨hxy,?_,?_⟩
    · intro he; rw [he] at hr; omega
    · rintro ⟨z,hxz,hzy,hne₁,hne₂⟩
      have h₁ := rk_mono hxz
      have h₂ := rk_mono hzy
      by_cases h : rk x=rk z
      · exact hne₁ (rk_equal hxz h)
      · exact hne₂ (rk_equal hzy (by omega))

def zeroPoint (hn : 0<n) : Pt m n k :=
  mkPt (fun _=>0) (by intro c; exact Nat.zero_le _) (fun j => ⟨⟨0,hn⟩,rfl⟩)

lemma zeroPoint_min (hn : 0<n) (x : Pt m n k) : leP (zeroPoint hn) x :=
  fun c => Nat.zero_le _
lemma zeroPoint_rank (hn : 0<n) : rk (zeroPoint (m:=m) (k:=k) hn)=0 := by
  simp [rk,zeroPoint]

#print axioms pointProduct_order
#print axioms cover_iff
#print axioms zeroPoint_rank
end
end Leck
