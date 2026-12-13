import ShortProfile

open scoped BigOperators
namespace ErdosMultiplicity

theorem finite_period_sum_shift {R : Type*} [AddCancelCommMonoid R] (f : ℕ→R) (T b : ℕ)
    (hper : ∀ i, f (i+T)=f i) :
    (∑ x∈Finset.range T, f (b+x))=∑ x∈Finset.range T, f x := by
  have H : (∑ x∈Finset.range (b+T), f x)=
       (∑ x∈Finset.range b, f x)+(∑ x∈Finset.range T, f x) := calc
    _ = ∑ x∈Finset.range (T+b), f x := by rw [Nat.add_comm b T]
    _ = (∑ x∈Finset.range T, f x)+(∑ x∈Finset.range b, f (T+x)) := Finset.sum_range_add f T b
    _ = _ := by
      simp_rw [show ∀ x, f (T+x)=f x by intro x; rw [Nat.add_comm T x,hper]]
      rw [add_comm]
  have K := Finset.sum_range_add f b T
  rw [H] at K
  exact (add_left_cancel K).symm

theorem period_artificial_anchor (D k : ℕ) :
    ∑ y∈Finset.range D.factorial,
      (if ((Finset.range D).filter (fun j => divisorProfile D (y+D.factorial-(j+1))=j+1)).card=k
        then (1:ℕ) else 0) =
    ∑ y∈Finset.range D.factorial, profileLevel D k y := by
  let T := D.factorial
  have hDT : D≤T := Nat.self_le_factorial D
  calc
    _ = ∑ y∈Finset.range T, profileLevel D k ((T-1)+y) := by
      apply Finset.sum_congr rfl
      intro y hy
      unfold profileLevel offsetCount
      have ht : 0<T := Nat.factorial_pos D
      have eq : T-1+y+1+D*T = y+T+D*T := by omega
      change (if ((Finset.range D).filter (fun j => divisorProfile D (y+T-(j+1))=j+1)).card=k then 1 else 0) =
        (if ((Finset.range D).filter (fun j => divisorProfile D (T-1+y+1+D*T-(j+1))=j+1)).card=k then 1 else 0)
      rw [eq]
      have hset : (Finset.range D).filter (fun j => divisorProfile D (y+T-(j+1))=j+1) =
          (Finset.range D).filter (fun j => divisorProfile D (y+T+D*T-(j+1))=j+1) := by
        apply Finset.filter_congr
        intro j hj
        have hJ := Finset.mem_range.mp hj
        rw [show y+T+D*T-(j+1)=y+T-(j+1)+D*T by omega,periodic_iterate (divisorProfile_periodic D)]
      rw [hset]
    _ = _ := finite_period_sum_shift (profileLevel D k) T (T-1) (profileLevel_periodic D k)

#print axioms period_artificial_anchor
end ErdosMultiplicity
