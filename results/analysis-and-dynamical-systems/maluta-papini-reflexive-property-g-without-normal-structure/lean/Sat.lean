import Center
noncomputable section
open scoped BigOperators InnerProductSpace
open Set
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : I → H} (he : Orthonormal ℝ e)
def L (e : I → H) {k : ℕ} (u : Fin k ↪ I) (p : H × ℝ) :=
  F e u p.1-p.2
lemma L_add {k : ℕ} (u : Fin k ↪ I) (p q : H × ℝ) :
    L e u (p+q) = L e u p+L e u q := by
  simp [L,F_add]; ring
lemma L_sub {k : ℕ} (u : Fin k ↪ I) (p q : H × ℝ) :
    L e u (p-q) = L e u p-L e u q := by
  simp [L,F_sub]; ring
lemma L_smul {k : ℕ} (u : Fin k ↪ I) (t : ℝ) (p : H × ℝ) :
    L e u (t • p) = t*L e u p := by
  simp [L,F_smul]; ring
include he
lemma L_abs {k : ℕ} (u : Fin k ↪ I) (p : H × ℝ) :
    |L e u p| ≤ N e p := by
  have B := (N_le_iff he p _).1 le_rfl
  rw [abs_le]
  unfold L
  constructor <;> linarith [B.2.2.1 k u,B.2.2.2 k u]
lemma L_sign {k : ℕ} (u : Fin k ↪ I) (p : H × ℝ) {s : ℝ}
    (hs : s=1 ∨ s= -1) : s*L e u p ≤ N e p := by
  rcases hs with rfl|rfl
  · simpa only [one_mul] using (le_abs_self _).trans (L_abs he u p)
  · simpa only [neg_mul,one_mul] using (neg_le_abs _).trans (L_abs he u p)
omit he in
lemma L_mid {k : ℕ} (u : Fin k ↪ I) (a x y : H × ℝ) :
    L e u (a-mid x y) = (L e u (a-x)+L e u (a-y))/2 := by
  rw [sub_mid,mid,L_smul,L_add]; ring
omit he in
def BadRadius (e : I → H) (C : Set (H × ℝ)) (D : ℝ) :=
  ∀ c : H × ℝ, ∀ r < D, ∃ a∈C, r < N e (a-c)
omit he in
def Saturates (e : I → H) (C : Set (H × ℝ)) (D s : ℝ) (c : H × ℝ) :=
  ∀ ε > 0, ∃ a∈C, ∃ (k : ℕ) (u : Fin k ↪ I), D-ε < s*L e u (a-c)
lemma shift_gap {C : Set (H × ℝ)} {D : ℝ} {c : H × ℝ} (hc : c∈C)
    (diam : ∀ a∈C, ∀ b∈C, N e (a-b) ≤ D)
    (hg : GoodCenter C D c) {s : ℝ} (hs : s=1 ∨ s= -1)
    {ε : ℝ} (hε : 0 < ε) (hslack : ∀ a∈C, ∀ (k : ℕ) (u : Fin k ↪ I), s*L e u (a-c) ≤ D-ε) :
    ∃ c' : H × ℝ, ∃ r<D, ∀ a∈C, N e (a-c') ≤ r := by
  obtain ⟨r,hr,hg⟩ := hg
  let δ := min ((D-r)/2) (ε/2)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hd1 : δ ≤ (D-r)/2 := min_le_left _ _
  have hd2 : δ ≤ ε/2 := min_le_right _ _
  let c' : H × ℝ := (c.1,c.2+s*δ)
  refine ⟨c',D-δ,by linarith,?_⟩
  intro a ha
  have ht := (hg a ha).2
  have hx := (hg a ha).1
  have B := (N_le_iff he _ _).1 (diam a ha c hc)
  have hL : ∀ (k : ℕ) (u : Fin k ↪ I), L e u (a-c') = L e u (a-c)+s*δ := by
    intro k u; simp [c',L]; ring
  have ht' : |a.2-c'.2| ≤ r+δ := by
    have H := abs_add_le (a.2-c.2) (-(s*δ))
    have eq : a.2-c'.2 = (a.2-c.2)+ -(s*δ) := by simp [c']; ring
    rw [eq]
    have hS : |-(s*δ)| = δ := by rcases hs with rfl|rfl <;> simp [abs_of_pos hd]
    linarith [H,hS]
  apply (N_le_iff he _ _).2
  refine ⟨?_,?_,?_,?_⟩
  · change ‖a.1-c.1‖/2 ≤ D-δ
    linarith
  · change |a.2-c'.2| ≤ D-δ
    linarith
  · intro k u
    change L e u (a-c') ≤ D-δ
    rw [hL]
    rcases hs with rfl|rfl
    · have h := hslack a ha k u; norm_num at h ⊢; linarith
    · have h := B.2.2.1 k u
      change L e u (a-c) ≤ D at h
      linarith
  · intro k u
    have eq : -F e u (a-c').1+(a-c').2 = -L e u (a-c') := by unfold L; ring
    rw [eq,hL]
    rcases hs with rfl|rfl
    · have h := B.2.2.2 k u
      have hh : -L e u (a-c) ≤ D := by unfold L; linarith
      linarith
    · have h := hslack a ha k u; norm_num at h ⊢; linarith
lemma saturates_good {C : Set (H × ℝ)} {D : ℝ} {c : H × ℝ} (hc : c∈C)
    (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D)
    (bad : BadRadius e C D) (hg : GoodCenter C D c)
    {s : ℝ} (hs : s=1 ∨ s= -1) : Saturates e C D s c := by
  intro ε hε
  by_contra! h
  obtain ⟨c',r,hr,H⟩ := shift_gap he hc diam hg hs hε h
  obtain ⟨a,ha,hA⟩ := bad c' r hr
  exact (not_lt_of_ge (H a ha)) hA
lemma saturates_all {C : Set (H × ℝ)} {D : ℝ} (hD : 0<D)
    (hne : C.Nonempty) (hconv : Convex ℝ C)
    (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D) (bad : BadRadius e C D)
    {s : ℝ} (hs : s=1 ∨ s= -1) {c : H × ℝ} (hc : c∈C) :
    Saturates e C D s c := by
  obtain ⟨y,hy,hyG⟩ := good_center he hD hne hconv diam
  have hm := saturates_good he (mid_mem hconv hc hy) diam bad (mix_good he diam hc hyG) hs
  intro ε hε
  obtain ⟨a,ha,k,u,hu⟩ := hm (ε/2) (by positivity)
  refine ⟨a,ha,k,u,?_⟩
  rw [L_mid] at hu
  have B := (L_sign he u (a-y) hs).trans (diam a ha y hy)
  linarith
end MP
