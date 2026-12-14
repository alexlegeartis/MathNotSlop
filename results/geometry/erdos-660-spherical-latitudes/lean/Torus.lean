import WithinRing
import Mathlib.Algebra.Polynomial.Roots
namespace OSP.Erdos660
open Polynomial

def shiftedIndex (N : ℕ) (k : ℤ) := ((N:ℤ)+k).toNat

noncomputable def polyTrace {K : Type*} [Field K] (N : ℕ) (s : ℤ) (C a b : K) :
    Polynomial K :=
  monomial N C - (monomial (shiftedIndex N s) a + monomial (shiftedIndex N (-s)) b)

theorem shifted_eval {K : Type*} [Field K] {N : ℕ} {k : ℤ}
    (h : 0≤(N:ℤ)+k) {t : K} (ht : t≠0) (a : K) :
    (monomial (shiftedIndex N k) a).eval t=t^N*(a*t^k) := by
  rw [eval_monomial,←zpow_natCast t (shiftedIndex N k)]
  have he : ((shiftedIndex N k : ℕ) : ℤ) = (N:ℤ)+k := Int.toNat_of_nonneg h
  rw [he,zpow_add₀ ht,zpow_natCast]
  ring

theorem polyTrace_eval {K : Type*} [Field K] (N : ℕ) (k : ℤ)
    (h : 0≤(N:ℤ)+k) (h' : 0≤(N:ℤ)-k) {t : K} (ht : t≠0) (C a b : K) :
    (polyTrace N k C a b).eval t = t^N*(C-(a*t^k+b*t^(-k))) := by
  unfold polyTrace
  rw [eval_sub,eval_add,eval_monomial,shifted_eval h ht,
    shifted_eval (by omega : 0≤(N:ℤ)+ -k) ht]
  ring

theorem polyTrace_coeff {K : Type*} [Field K]
    (N : ℕ) (s k : ℤ) (C a b : K)
    (hs : 0≤(N:ℤ)+s) (hs' : 0≤(N:ℤ)-s) (hk : 0≤(N:ℤ)+k) :
    (polyTrace N s C a b).coeff (shiftedIndex N k) =
        (if k=0 then C else 0) - ((if k=s then a else 0)+(if k= -s then b else 0)) := by
  have E (i j : ℤ) (hi : 0≤(N:ℤ)+i) (hj : 0≤(N:ℤ)+j) :
      shiftedIndex N i = shiftedIndex N j ↔ i=j := by
    unfold shiftedIndex
    omega
  have HN : N=shiftedIndex N 0 := by simp [shiftedIndex]
  have E0 : N=shiftedIndex N k ↔ k=0 := by
    calc
      (N = shiftedIndex N k) ↔ shiftedIndex N 0 = shiftedIndex N k := by simp [shiftedIndex]
      _ ↔ k=0 := (E _ _ (by omega) hk).trans eq_comm
  unfold polyTrace
  simp only [coeff_sub,coeff_add,coeff_monomial, E0, E _ _ hs hk,
    E _ _ (by omega : 0≤(N:ℤ)+ -s) hk]
  simp only [eq_comm]

theorem trace_coset_coefficients {K : Type*} [Field K] [Infinite K]
    (s q : ℤ) (C D a b c d : K)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hn : s≠0 ∨ q≠0)
    (he : ∀ t:K, t≠0 → C-(a*t^s+b*t^(-s))=D-(c*t^q+d*t^(-q))) :
    C=D ∧ a*b=c*d ∧ (s=q ∨ s= -q) := by
  let N := s.natAbs+q.natAbs
  have hx : 0≤(N:ℤ)+s := by dsimp [N]; omega
  have hy : 0≤(N:ℤ)-s := by dsimp [N]; omega
  have hu : 0≤(N:ℤ)+q := by dsimp [N]; omega
  have hv : 0≤(N:ℤ)-q := by dsimp [N]; omega
  have H : polyTrace N s C a b = polyTrace N q D c d := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
    intro t ht
    have Ht : t≠0 := by simpa using ht.2
    change (polyTrace N s C a b).eval t=(polyTrace N q D c d).eval t
    rw [polyTrace_eval N s hx hy Ht,polyTrace_eval N q hu hv Ht,he t Ht]
  have E (k : ℤ) (Hk : 0≤(N:ℤ)+k) :
      (if k=0 then C else 0) - ((if k=s then a else 0)+(if k= -s then b else 0)) =
      (if k=0 then D else 0) - ((if k=q then c else 0)+(if k= -q then d else 0)) := by
    have hh := congrArg (fun P : Polynomial K => P.coeff (shiftedIndex N k)) H
    simpa only [polyTrace_coeff N s k C a b hx hy Hk,
      polyTrace_coeff N q k D c d hu hv Hk] using hh
  have hs : s≠0 := by
    intro h
    have hq : q≠0 := hn.resolve_left (by simp [h])
    have hh := E q hu
    have Hneg : q≠ -q := by omega
    simp [h,hq,Hneg,hc] at hh
  have hsneg : s≠ -s := by omega
  have hmatch : s=q ∨ s= -q := by
    by_contra! h
    have hh := E s hx
    simp [hs,hsneg,h.1,h.2,ha] at hh
  have hq : q≠0 := by intro h; rcases hmatch with e|e <;> simp [h,hs] at e
  have E0 := E 0 (by omega)
  simp [hs,hq,Ne.symm hs,Ne.symm hq] at E0
  refine ⟨E0,?_,hmatch⟩
  rcases hmatch with e|e
  · have H1 := E s hx
    have H2 := E (-s) (by omega)
    simp [←e,hs,hsneg,Ne.symm hsneg] at H1 H2
    rw [H1,H2]
  · have e' : q= -s := by omega
    have H1 := E s hx
    have H2 := E (-s) (by omega)
    simp [e',hs,hsneg,Ne.symm hsneg] at H1 H2
    rw [H1,H2,mul_comm]

#print axioms trace_coset_coefficients
end OSP.Erdos660
