import Global
open scoped BigOperators
namespace Winter
noncomputable section

def sm {d : ℕ} (a : ℝ) (u : Pt d) : Pt d := fun k => a*u k
def combo {V : Type} [Fintype V] {d : ℕ} (p : V → Pt d) (w : V → ℝ) : Pt d :=
  fun k => ∑ i, w i*p i k
def supported {V : Type} [DecidableEq V] (F : Finset V) (w : V → ℝ) : Prop :=
  ∀ i, i ∉ F → w i=0

theorem ip_symm {d : ℕ} (a b : Pt d) : ip a b = ip b a := by
  unfold ip
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ip_add {d : ℕ} (a b c : Pt d) : ip a (b+c)=ip a b+ip a c := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_add]

theorem ip_sm {d : ℕ} (a b : Pt d) (s : ℝ) : ip a (sm s b)=s*ip a b := by
  unfold ip sm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ip_sub {d : ℕ} (a b c : Pt d) : ip a (b-c)=ip a b-ip a c := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_sub]

theorem ip_combo {V : Type} [Fintype V] {d : ℕ}
    (a : Pt d) (p : V → Pt d) (w : V → ℝ) :
    ip a (combo p w) = ∑ i, w i*ip a (p i) := by
  unfold ip combo
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem combo_sub {V : Type} [Fintype V] {d : ℕ}
    (p : V → Pt d) (v w : V → ℝ) :
    combo p (v-w)=combo p v-combo p w := by
  funext k
  simp [combo, sub_mul, Finset.sum_sub_distrib]

theorem combo_add {V : Type} [Fintype V] {d : ℕ}
    (p : V → Pt d) (v w : V → ℝ) :
    combo p (v+w)=combo p v+combo p w := by
  funext k
  simp [combo, add_mul, Finset.sum_add_distrib]

theorem combo_sm {V : Type} [Fintype V] {d : ℕ}
    (p : V → Pt d) (w : V → ℝ) (a : ℝ) :
    combo p (fun i => a*w i)=sm a (combo p w) := by
  funext k
  simp [combo,sm,Finset.mul_sum,mul_assoc]

theorem r2_add {d : ℕ} (a b : Pt d) : r2 (a+b)=r2 a+r2 b+2*ip a b := by
  unfold r2
  rw [ip_add,ip_symm (a+b) a,ip_symm (a+b) b,ip_add,ip_add,ip_symm b a]
  ring

theorem r2_sm {d : ℕ} (a : Pt d) (s : ℝ) : r2 (sm s a)=s^2*r2 a := by
  unfold r2
  rw [ip_sm,ip_symm (sm s a) a,ip_sm]
  ring

theorem d2_r2_sub {d : ℕ} (a b : Pt d) : d2 a b=r2 (a-b) := by
  unfold d2 r2 ip
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.sub_apply]
  ring

theorem ip_combo_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} {F : Finset V} {u : Pt d}
    (hu : ∀ i ∈ F, ip u (p i)=0) {w : V → ℝ} (hw : supported F w) :
    ip u (combo p w)=0 := by
  rw [ip_combo]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ F
  · simp [hu i hi]
  · simp [hw i hi]

theorem gram_combo {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} {F G : Finset V} (hFG : F ⊆ G)
    (hg : ∀ i ∈ G, ∀ j ∈ G, ip (p i) (p j)=ip (q i) (q j))
    {w v : V → ℝ} (hw : supported F w) (hv : supported F v) :
    ip (combo p w) (combo p v)=ip (combo q w) (combo q v) := by
  simp_rw [ip_combo,ip_symm (combo p w),ip_symm (combo q w),ip_combo]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ F
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ F
    · rw [hg i (hFG hi) j (hFG hj)]
    · simp [hw j hj]
  · simp [hv i hi]

theorem r2_residual_equal {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} {F G : Finset V} (hFG : F ⊆ G)
    (hg : ∀ i ∈ G, ∀ j ∈ G, ip (p i) (p j)=ip (q i) (q j))
    {i : V} (hi : i ∈ G) {w : V → ℝ} (hw : supported F w) :
    r2 (p i-combo p w)=r2 (q i-combo q w) := by
  have hh (z : V → Pt d) : r2 (z i-combo z w)=r2 (z i)+r2 (combo z w)-2*ip (z i) (combo z w) := by
    rw [← d2_r2_sub,d2_formula]
  have hh' (z : V → Pt e) : r2 (z i-combo z w)=r2 (z i)+r2 (combo z w)-2*ip (z i) (combo z w) := by
    rw [← d2_r2_sub,d2_formula]
  rw [hh,hh']
  have hr : r2 (p i)=r2 (q i) := hg i hi i hi
  have hC : r2 (combo p w)=r2 (combo q w) := gram_combo hFG hg hw hw
  have hD : ip (p i) (combo p w)=ip (q i) (combo q w) := by
    rw [ip_combo,ip_combo]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ F
    · rw [hg i hi j (hFG hj)]
    · simp [hw j hj]
  rw [hr,hC,hD]

theorem residual_lower {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {p : V → Pt d} {F : Finset V} {u : Pt d} (hu : r2 u=1)
    (ho : ∀ j ∈ F, ip u (p j)=0) {i : V} {v : V → ℝ} {a : ℝ}
    (hv : supported F v) (hd : p i=combo p v+sm a u)
    {w : V → ℝ} (hw : supported F w) :
    a^2 ≤ r2 (p i-combo p w) := by
  have hs : supported F (v-w) := fun j hj => by simp [hv j hj,hw j hj]
  have he : p i-combo p w=combo p (v-w)+sm a u := by
    rw [hd,combo_sub]
    abel
  rw [he,r2_add,r2_sm,hu,mul_one,ip_sm,ip_symm (combo p (v-w)) u,ip_combo_zero ho hs,mul_zero,mul_zero,add_zero]
  linarith [r2_nonneg (combo p (v-w))]

theorem exact_residual {V : Type} [Fintype V] {d : ℕ}
    {p : V → Pt d} {u : Pt d} (hu : r2 u=1) {i : V} {w : V → ℝ} {a : ℝ}
    (hd : p i=combo p w+sm a u) :
    r2 (p i-combo p w)=a^2 := by
  rw [hd,show combo p w+sm a u-combo p w=sm a u by abel,r2_sm,hu,mul_one]

theorem equal_residual_scalar {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {p : V → Pt d} {q : V → Pt e} {F G : Finset V} (hFG : F ⊆ G)
    (hg : ∀ i ∈ G, ∀ j ∈ G, ip (p i) (p j)=ip (q i) (q j))
    {i : V} (hi : i ∈ G) {u : Pt d} {v : Pt e} (hu : r2 u=1) (hv : r2 v=1)
    (hou : ∀ j ∈ F, ip u (p j)=0) (hov : ∀ j ∈ F, ip v (q j)=0)
    {w w' : V → ℝ} (hw : supported F w) (hw' : supported F w')
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpa : p i=combo p w+sm a u) (hqb : q i=combo q w'+sm b v) :
    a=b := by
  have h₁ := residual_lower hv hov hw' hqb hw
  rw [← r2_residual_equal hFG hg hi hw, exact_residual hu hpa] at h₁
  have h₂ := residual_lower hu hou hw hpa hw'
  rw [r2_residual_equal hFG hg hi hw', exact_residual hv hqb] at h₂
  nlinarith
end
end Winter
