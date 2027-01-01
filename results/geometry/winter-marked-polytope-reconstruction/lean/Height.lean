import Radical
import Sabitov
open scoped BigOperators Polynomial
namespace Winter
open Polynomial
noncomputable section

def dot2 (a b : P2) : ℝ := a.1*b.1 + a.2*b.2

theorem det_sq_formula (a b : P2) (t A B L : ℝ)
    (ha : sq2 a+t=A) (hb : sq2 b+t=B) (hl : dist2 a b=L) :
    det2 a b ^ 2 = L * (A-t) - ((A-B+L)/2)^2 := by
  have hadd : dot2 a b = (A+B-2*t-L)/2 := by
    unfold sq2 at ha hb
    unfold dist2 at hl
    unfold dot2
    linarith
  have hdet : det2 a b ^ 2 = sq2 a * sq2 b - dot2 a b ^ 2 := by
    unfold det2 sq2 dot2
    ring
  rw [hdet,hadd,show sq2 a=A-t by linarith,show sq2 b=B-t by linarith]
  ring

def Heights {m : ℕ} (e : Equiv.Perm (Fin m)) (A L : Fin m → ℝ) : Set ℝ :=
  {t | ∃ (x : Fin m → P2) (h : ℝ), t = h^2 ∧
    (∀ i, sq2 (x i)+t = A i) ∧ (∀ i, dist2 (x i) (x (e i)) = L i) ∧
    0 < ∑ i, det2 (x i) (x (e i))}

theorem finite_heights (sab : SabitovInput) {m : ℕ} (e : Equiv.Perm (Fin m))
    (he : ∀ i, e i ≠ i) (A L : Fin m → ℝ) :
    (Heights e A L).Finite := by
  classical
  let V := {v : ℝ | ∃ (x : Fin m → P2) (h : ℝ),
      (∀ i, sq2 (x i)+h^2 = A i) ∧
      (∀ i, dist2 (x i) (x (e i)) = L i) ∧
      v = h * ∑ i, det2 (x i) (x (e i))}
  have hV : V.Finite := suspension_volumes sab e he A L
  let p (v : ℝ) (i : Fin m) : ℝ[X] :=
    C (1/v^2) * (C (L i) * (C (A i)-X) -
      C (((A i - A (e i) + L i)/2)^2))
  let T (v : ℝ) : Set ℝ := {t | ∃ y : Fin m → ℝ,
      (∀ i, y i ^ 2 = (p v i).eval t) ∧ t * (∑ i, y i)^2=1}
  have hT (v : ℝ) : (T v).Finite := finite_radical_height (p v)
  apply ((Set.finite_singleton (0:ℝ)).union (hV.biUnion fun v _ => hT v)).subset
  rintro t ⟨x,h,ht,hr,hl,ha⟩
  by_cases hz : t=0
  · exact Or.inl hz
  · right
    let v := h * ∑ i, det2 (x i) (x (e i))
    have hv : v ∈ V := ⟨x,h,fun i => by rw [← ht]; exact hr i,hl,rfl⟩
    refine Set.mem_biUnion hv ?_
    have hvne : v ≠ 0 := mul_ne_zero (fun hzero => hz (by rw [ht,hzero]; norm_num)) ha.ne'
    refine ⟨fun i => det2 (x i) (x (e i))/v, ?_, ?_⟩
    · intro i
      have hh := det_sq_formula (x i) (x (e i)) t (A i) (A (e i)) (L i)
        (hr i) (hr (e i)) (hl i)
      rw [div_pow, hh]
      simp [p, div_eq_mul_inv]
      ring
    · rw [← Finset.sum_div]
      dsimp [v]
      rw [ht]
      field_simp [ha.ne', show h ≠ 0 from fun e => hz (by rw [ht,e]; norm_num)]

end
end Winter
