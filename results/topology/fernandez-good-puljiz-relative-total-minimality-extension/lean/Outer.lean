import Base
import Periods
open Function Set Topology TopologicalSpace
namespace FGP
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
  {r : ℕ} [NeZero r] {B : Set Y} {H : Y → Y} {G : Z → Z}
lemma copy_iter (q : ZMod r → Y → Z) (step : ∀ j x, G (q j x) = q (j+1) (H x))
    (n : ℕ) (j : ZMod r) (x : Y) : G^[n] (q j x) = q (j+n) (H^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,step,iterate_succ_apply',Nat.cast_succ,add_assoc]
lemma fill_copy (q : ZMod r → Y → Z) (cq : ∀ j, Continuous (q j))
    (step : ∀ j x, G (q j x) = q (j+1) (H x)) (inj : Injective G)
    (dense : DensePowers B H) {L : Set Z} (cl : IsCompact L)
    {k : ℕ} (hk : 0 < k) (ret : IsPeriodicPt (fun A : Set Z => G '' A) k L)
    (j : ZMod r) (u : ℤ → Y) (hu : FullOrbit H u) (out : u 0 ∉ B)
    (hit : q j (u 0) ∈ L) : range (q j) ⊆ L := by
  let n := k*r
  have pos : 0 < n := Nat.mul_pos hk (NeZero.pos r)
  have e : (fun A : Set Z => G '' A)^[n] L = L :=
    ret.trans_dvd (dvd_mul_right k r)
  rw [image_iter] at e
  have iffG (z : Z) : G^[n] z ∈ L ↔ z ∈ L := by
    constructor
    · intro h
      have h' : G^[n] z ∈ G^[n] '' L := by rwa [e]
      obtain ⟨y,hy,eq⟩ := h'
      exact inj.iterate n eq ▸ hy
    · intro h
      exact (show G^[n] '' L ⊆ L from le_of_eq e) (mem_image_of_mem _ h)
  have it (t : ℤ) (m : ℕ) : H^[m] (u t) = u (t+m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [iterate_succ_apply',ih,hu _,Nat.cast_succ,add_assoc]
  have cyc (t : ℤ) : q j (u (n*(t+1))) ∈ L ↔ q j (u (n*t)) ∈ L := by
    have v := iffG (q j (u (n*t)))
    rw [copy_iter q step,it,show (n : ZMod r)=0 by simp [n],add_zero] at v
    simpa only [mul_add,mul_one] using v
  have sub : range (fun t : ℤ => u ((n:ℤ)*t)) ⊆ q j ⁻¹' L := by
    rintro _ ⟨t,rfl⟩
    change q j (u (n*t)) ∈ L
    induction t using Int.induction_on with
    | zero => simpa using hit
    | succ m ih => exact (cyc _).mpr ih
    | pred m ih => exact (cyc _).mp (by rw [sub_add_cancel]; exact ih)
  rintro _ ⟨x,rfl⟩
  exact closure_minimal sub (cl.isClosed.preimage (cq j)) (dense u hu out n pos x)
end FGP
