import Product
open scoped ENNReal
namespace Janson
theorem tv_iid_bound {α : Type*} (p q : DLaw α) (ε : ℝ≥0∞) (h : TVClose p q ε)
    (n : ℕ) : TVClose (iid p n) (iid q n) (n * ε) := by
  classical
  induction n with
  | zero =>
    have e : iid p 0 = iid q 0 := by apply DLaw.ext; intro z; simp [iid,iidMass]
    intro A
    simp [e]
  | succ n ih =>
    intro A
    let B (x : α) := {y : Fin n → α | Fin.cons x y ∈ A}
    let C (y : Fin n → α) := {x : α | Fin.cons x y ∈ A}
    let D (r s : DLaw α) := ∑' x, r x * (iid s n).prob (B x)
    have flip (r s : DLaw α) : D r s = ∑' y, r.prob (C y) * iidMass s y := by
      unfold D DLaw.prob
      simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro y
      apply tsum_congr
      intro x
      by_cases hx : Fin.cons x y ∈ A <;> simp [B,C,iid,hx]
    have diag (r : DLaw α) : (iid r (n+1)).prob A = D r r := by
      unfold D DLaw.prob
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq,ENNReal.tsum_prod']
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      change (if Fin.cons x y ∈ A then iidMass r (Fin.cons x y) else 0) = _
      by_cases hx : Fin.cons x y ∈ A <;> simp [B,iid,hx,iidMass_cons]
    have one (r s : DLaw α) (hr : TVClose r s ε)
        (hs : TVClose (iid r n) (iid s n) (n*ε)) :
        D r r ≤ D s s + (n*ε + ε) := by
      have ht : ∑' x, r x = 1 := r.total
      calc
        D r r ≤ ∑' x, r x * ((iid s n).prob (B x) + n*ε) :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hs (B x)).1
        _ = D r s + n*ε := by
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,ht,one_mul] <;> rfl
        _ ≤ (D s s + ε) + n*ε := by
          apply add_le_add _ le_rfl
          rw [flip,flip]
          calc
            _ ≤ ∑' y, (s.prob (C y) + ε)*iidMass s y :=
              ENNReal.tsum_le_tsum fun y => mul_le_mul' (hr (C y)).1 le_rfl
            _ = _ := by simp_rw [add_mul,ENNReal.tsum_add,ENNReal.tsum_mul_left,iidMass_total,mul_one]
        _ = _ := by ac_rfl
    rw [diag,diag,Nat.cast_succ,add_mul,one_mul]
    exact ⟨one p q h ih,one q p (tv_symm h) (tv_symm ih)⟩
end Janson
