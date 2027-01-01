import Unique

open Finset Function
namespace Christensen

abbrev HostCode (k : ℕ) := Bool ⊕ (Fin k × Bool)

def single {k : ℕ} (a : Fin k) (b : Bool) : Fin (k+1) :=
  if b then a.succ else a.castSucc

def low {k : ℕ} (a c : Fin k) : Fin (k+1) := (min a c).castSucc
def high {k : ℕ} (a c : Fin k) : Fin (k+1) := (max a c).succ

theorem low_lt_high {k : ℕ} (a c : Fin k) : low a c < high a c := by
  apply Fin.le_castSucc_iff.mp
  exact Fin.castSucc_le_castSucc_iff.mpr ((min_le_left _ _).trans (le_max_left _ _))

def host {k : ℕ} (a : Fin k) : HostCode k → Part (k+1)
  | Sum.inl b => oneOut (single a b)
  | Sum.inr cb => twoOut (low a cb.1) (high a cb.1) cb.2

theorem single_inj {k : ℕ} (a : Fin k) : Function.Injective (single a) := by
  intro b c he
  cases b <;> cases c <;> simp [single] at he ⊢
  all_goals have hh := congrArg Fin.val he; simp at hh

theorem minmax_inj {k : ℕ} (a u v : Fin k)
    (hmin : min a u = min a v) (hmax : max a u = max a v) : u=v := by
  by_cases hu : u≤a <;> by_cases hv : v≤a
  · simpa [min_eq_right hu,min_eq_right hv] using hmin
  · have h1 : u=a := by simpa [min_eq_right hu,min_eq_left (le_of_not_ge hv)] using hmin
    have h2 : a=v := by simpa [max_eq_left hu,max_eq_right (le_of_not_ge hv)] using hmax
    exact h1.trans h2
  · have h1 : a=v := by simpa [min_eq_left (le_of_not_ge hu),min_eq_right hv] using hmin
    have h2 : u=a := by simpa [max_eq_right (le_of_not_ge hu),max_eq_left hv] using hmax
    exact h2.trans h1
  · simpa [max_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hv)] using hmax

theorem host_inj {k : ℕ} (hk : 4≤k) (a : Fin k) : Function.Injective (host a) := by
  intro i j he
  cases i with
  | inl b =>
    cases j with
    | inl c =>
      exact congrArg Sum.inl (single_inj a (one_inj (by omega : 3≤k+1) he))
    | inr c =>
      exact (one_two_ne (by omega : 5≤k+1) _ _ _ _ (low_lt_high a c.1).ne he).elim
  | inr b =>
    cases j with
    | inl c =>
      exact (one_two_ne (by omega : 5≤k+1) _ _ _ _ (low_lt_high a b.1).ne he.symm).elim
    | inr c =>
      have hh := two_sorted_inj (by omega : 5≤k+1) (low_lt_high a b.1) (low_lt_high a c.1) he
      have hmin : min a b.1 = min a c.1 := by
        exact Fin.castSucc_inj.mp hh.1
      have hmax : max a b.1 = max a c.1 := by
        exact Fin.succ_inj.mp hh.2.1
      exact congrArg Sum.inr (Prod.ext (minmax_inj a _ _ hmin hmax) hh.2.2)

theorem host_contains {k : ℕ} (hk : 4≤k) (a : Fin k) (code : HostCode k) :
    Contains (host a code) (oneOut a) := by
  cases code with
  | inl b =>
    apply (one_contains_iff hk _ a).mpr
    cases b <;> simp [host,single]
  | inr cb =>
    apply (two_contains_iff hk (low_lt_high a cb.1) cb.2 a).mpr
    by_cases h : a≤cb.1
    · exact Or.inl (by simp [low,min_eq_left h])
    · exact Or.inr (by simp [high,max_eq_left (le_of_not_ge h)])

theorem host_complete {k : ℕ} (hk : 4≤k) (a : Fin k) (P : Part (k+1))
    (h : Contains P (oneOut a)) : ∃ c : HostCode k, host a c = P := by
  obtain ⟨p,hp⟩ := (contains_delete _ _).mp h
  rcases classify_delete (by omega : 2≤k) P p a hp with he|⟨b,he⟩
  · by_cases hlt : a.castSucc<p
    · refine ⟨Sum.inl false,?_⟩
      rw [he,Fin.succAbove_of_castSucc_lt p a hlt]
      rfl
    · refine ⟨Sum.inl true,?_⟩
      rw [he,Fin.succAbove_of_le_castSucc p a (le_of_not_gt hlt)]
      rfl
  · by_cases hlt : a.castSucc<p
    · have hp0 : 0<p.val := by
        have hval : a.val < p.val := hlt
        omega
      let c : Fin k := ⟨p.val-1,by omega⟩
      have hc : c.succ=p := by
        apply Fin.ext
        change p.val-1+1=p.val
        omega
      have hac : a≤c := by
        have hval : a.val < p.val := hlt
        change a.val≤p.val-1
        omega
      refine ⟨Sum.inr (c,b),?_⟩
      rw [he,Fin.succAbove_of_castSucc_lt p a hlt]
      simp [host,low,high,min_eq_left hac,max_eq_right hac,hc]
    · have hle : p≤a.castSucc := le_of_not_gt hlt
      let c : Fin k := ⟨p.val,by have hval : p.val≤a.val := hle; omega⟩
      have hc : c.castSucc=p := Fin.ext rfl
      have hca : c≤a := hle
      refine ⟨Sum.inr (c,b),?_⟩
      rw [he,Fin.succAbove_of_le_castSucc p a hle]
      simp only [host,low,high,min_eq_right hca,max_eq_left hca,hc]
      exact two_swap p a.succ b (Fin.le_castSucc_iff.mp hle).ne

theorem hosts_eq_image {k : ℕ} (hk : 4≤k) (a : Fin k) :
    (hosts (oneOut a) : Finset (Part (k+1))) = (univ : Finset (HostCode k)).image (host a) := by
  classical
  ext P
  rw [mem_hosts,mem_image]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := host_complete hk a P h
    exact ⟨c,mem_univ _,hc⟩
  · rintro ⟨c,_,rfl⟩
    exact host_contains hk a c

theorem hosts_count {k : ℕ} (hk : 4≤k) (a : Fin k) :
    (hosts (oneOut a) : Finset (Part (k+1))).card = 2+2*k := by
  classical
  rw [hosts_eq_image hk a,card_image_of_injective _ (host_inj hk a)]
  simp [mul_comm]

end Christensen
