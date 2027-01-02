import Core
namespace FDColor
open Finset
variable {E : Type*} [DecidableEq E] (c : E → E → ℕ)
def Small (s : Finset E) (n : ℕ) := ∀ x ∈ s, ∀ y ∈ s, c x y ≤ n
variable (z : ∀ x, c x x = 0) (pos : ∀ x y, x ≠ y → 0 < c x y)
  (sy : ∀ x y, c x y = c y x)
  (tri : ∀ x y z, c x z ≤ max (c x y) (c y z))
  (noMono : ∀ x y z, 0 < c x y → c x y = c y z → c x y = c x z → False)
include sy tri noMono
lemma split_block {s : Finset E} {n : ℕ} (h : Small c s (n+1)) (hs : s.Nonempty) :
    ∃ a b : Finset E, a ⊆ s ∧ b ⊆ s ∧ a.card + b.card = s.card ∧
      Small c a n ∧ Small c b n ∧ ∀ x ∈ a, ∀ y ∈ b, c x y = n+1 := by
  obtain ⟨v,hv⟩ := hs
  refine ⟨s.filter (fun x => c v x ≤ n),s.filter (fun x => ¬ c v x ≤ n),
    filter_subset _ _,filter_subset _ _,?_,?_,?_,?_⟩
  · exact card_filter_add_card_filter_not _
  · intro x hx y hy
    exact (tri x v y).trans (max_le (by rw [sy x v]; exact (mem_filter.mp hx).2) (mem_filter.mp hy).2)
  · intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    have ha := h v hv x hx
    have hb := h v hv y hy
    have hc := h x hx y hy
    by_contra hn
    exact noMono v x y (by omega) (by omega) (by omega)
  · intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    have ha := tri v x y
    have hb := h x hx y hy
    omega
include pos
lemma size_bound (n : ℕ) (s : Finset E) (h : Small c s n) : s.card ≤ 2^n := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    exact (pos x y hne).not_ge (h x hx y hy)
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · simp [he]
    obtain ⟨a,b,_,_,hc,ha,hb,_⟩ := split_block c sy tri noMono h hs
    rw [pow_succ]
    have h1 := ih a ha
    have h2 := ih b hb
    omega
lemma halves {n : ℕ} {s : Finset E} (h : Small c s (n+1)) (hs : s.card = 2^(n+1)) :
    ∃ a b : Finset E, a ⊆ s ∧ b ⊆ s ∧ a.card = 2^n ∧ b.card = 2^n ∧
      Small c a n ∧ Small c b n ∧ ∀ x ∈ a, ∀ y ∈ b, c x y = n+1 := by
  have hn := Finset.card_pos.mp (show 0 < s.card by rw [hs]; exact Nat.pow_pos (by decide))
  obtain ⟨a,b,ha,hb,hc,ua,ub,hx⟩ := split_block c sy tri noMono h hn
  have h1 := size_bound c pos sy tri noMono n a ua
  have h2 := size_bound c pos sy tri noMono n b ub
  rw [pow_succ] at hs
  exact ⟨a,b,ha,hb,by omega,by omega,ua,ub,hx⟩
lemma realize (n : ℕ) (s : Finset E) (h : Small c s n) (hs : s.card = 2^n)
    (k : ℕ) (hk : 0 < k) (hu : k ≤ n) : ∃ x ∈ s, ∃ y ∈ s, c x y = k := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h1,h2,ua,_,hx⟩ := halves c pos sy tri noMono h hs
    by_cases he : k = n+1
    · obtain ⟨x,hx'⟩ := Finset.card_pos.mp (show 0 < a.card by rw [h1]; exact Nat.pow_pos (by decide))
      obtain ⟨y,hy'⟩ := Finset.card_pos.mp (show 0 < b.card by rw [h2]; exact Nat.pow_pos (by decide))
      exact ⟨x,ha hx',y,hb hy',(hx x hx' y hy').trans he.symm⟩
    obtain ⟨x,xx,y,yy,hh⟩ := ih a ua h1 (by omega)
    exact ⟨x,ha xx,y,ha yy,hh⟩
lemma saturated_top {n : ℕ} {s : Finset E} (hn : 3 ≤ n)
    (h : Small c s n) (hs : s.card = 2^n) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ u ∈ s, ∃ v ∈ s, c x y = n-1 ∧ c u v = n-2 ∧
      c x u = n ∧ c x v = n ∧ c y u = n ∧ c y v = n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a,b,ha,hb,h1,h2,ua,ub,hx⟩ := halves c pos sy tri noMono h hs
    obtain ⟨x,xx,y,yy,hxy⟩ := realize c pos sy tri noMono n a ua h1 (n+1-1) (by omega) (by omega)
    obtain ⟨u,uu,v,vv,huv⟩ := realize c pos sy tri noMono n b ub h2 (n+1-2) (by omega) (by omega)
    exact ⟨x,ha xx,y,ha yy,u,hb uu,v,hb vv,hxy,huv,hx x xx u uu,hx x xx v vv,
      hx y yy u uu,hx y yy v vv⟩
end FDColor
