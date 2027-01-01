import Code
open scoped BigOperators
namespace Winter
noncomputable section

abbrev Pt (d : ℕ) := Fin d → ℝ
def ip {d : ℕ} (a b : Pt d) : ℝ := ∑ k, a k*b k
def r2 {d : ℕ} (a : Pt d) : ℝ := ip a a
def d2 {d : ℕ} (a b : Pt d) : ℝ := ∑ k, (a k-b k)^2
def gram {V : Type} {d : ℕ} (x : V → Pt d) : V → V → ℝ :=
  fun i j => ip (x i) (x j)
theorem d2_formula {d : ℕ} (a b : Pt d) : d2 a b = r2 a+r2 b-2*ip a b := by
  simp only [d2,r2,ip, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem r2_nonneg {d : ℕ} (a : Pt d) : 0 ≤ r2 a := by
  unfold r2 ip
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))

theorem r2_eq_zero {d : ℕ} {a : Pt d} : r2 a=0 ↔ a=0 := by
  constructor
  · intro h
    funext k
    have hh := Finset.single_le_sum (f:=fun i => a i*a i)
      (fun i _ => mul_self_nonneg (a i)) (Finset.mem_univ k)
    change a k*a k ≤ r2 a at hh
    rw [h] at hh
    change a k=0
    nlinarith
  · rintro rfl
    simp [r2,ip]

/-- Every exposed face, including empty and full, as its exact set of labels. -/
def Face {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (F : Finset V) : Prop :=
  ∃ (a : Pt d) (c : ℝ), ∀ i, ip a (x i) ≤ c ∧ (i ∈ F ↔ ip a (x i)=c)

def IsPoly {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (x : V → Pt d) : Prop :=
  Nonempty V ∧ ∀ i, Face x {i}

def Edge {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (i j : V) : Prop := i ≠ j ∧ Face x {i,j}

def TwoFace {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (F : Finset V) : Prop :=
  Face x F ∧ 3 ≤ F.card ∧ ∀ G, Face x G → G ⊂ F → G.card ≤ 2

def SameFaces {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (x : V → Pt d) (y : V → Pt e) : Prop :=
  ∀ F, Face x F ↔ Face y F

def Facet {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (F : Finset V) : Prop :=
  Face x F ∧ F ≠ Finset.univ ∧ ∀ G, Face x G → F ⊂ G → G=Finset.univ

def Ridge {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (F : Finset V) : Prop :=
  Face x F ∧ F.Nonempty ∧ F ≠ Finset.univ ∧ ¬ Facet x F ∧
  ∀ G, Face x G → F ⊂ G → G ≠ Finset.univ → Facet x G

/-- All relative interior points of a finite convex hull are exactly the
    combinations with positive weights at every listed vertex. -/
def RelIntZero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (x : V → Pt d) (F : Finset V) : Prop :=
  ∃ w : V → ℝ, (∀ i, i ∈ F → 0 < w i) ∧ (∀ i, i ∉ F → w i=0) ∧
    (∑ i, w i)=1 ∧ ∀ k, ∑ i, w i*x i k=0

theorem twoFace_iff {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {x : V → Pt d} {y : V → Pt e} (h : SameFaces x y) (F : Finset V) :
    TwoFace x F ↔ TwoFace y F := by
  constructor <;> rintro ⟨hf,hc,hm⟩
  · exact ⟨(h F).mp hf,hc,fun G hG hss => hm G ((h G).mpr hG) hss⟩
  · exact ⟨(h F).mpr hf,hc,fun G hG hss => hm G ((h G).mp hG) hss⟩

theorem edge_iff {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {x : V → Pt d} {y : V → Pt e} (h : SameFaces x y) (i j : V) :
    Edge x i j ↔ Edge y i j := and_congr_right (fun _ => h _)

theorem gram_congr_iff {V : Type} {d e : ℕ} (x : V → Pt d) (y : V → Pt e) :
    gram x=gram y ↔
      (∀ i, r2 (x i)=r2 (y i)) ∧ ∀ i j, d2 (x i) (x j)=d2 (y i) (y j) := by
  constructor
  · intro h
    have hh (i j : V) := congrFun (congrFun h i) j
    refine ⟨fun i => hh i i,?_⟩
    intro i j
    rw [d2_formula,d2_formula]
    change r2 (x i)+r2 (x j)-2*gram x i j = r2 (y i)+r2 (y j)-2*gram y i j
    rw [show r2 (x i)=r2 (y i) from hh i i,show r2 (x j)=r2 (y j) from hh j j,hh]
  · rintro ⟨hr,hd⟩
    funext i j
    have hh := hd i j
    rw [d2_formula,d2_formula,hr,hr] at hh
    exact (by change ip (x i) (x j)=ip (y i) (y j); linarith)

theorem relint_transfer {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    {x : V → Pt d} {y : V → Pt e} {F : Finset V}
    (h : ∀ i ∈ F, ∀ j ∈ F, ip (x i) (x j)=ip (y i) (y j))
    (hr : RelIntZero x F) : RelIntZero y F := by
  obtain ⟨w,hpos,hzero,hsum,hx⟩ := hr
  refine ⟨w,hpos,hzero,hsum,?_⟩
  let a : Pt d := fun k => ∑ i, w i*x i k
  let b : Pt e := fun k => ∑ i, w i*y i k
  have ha : a=0 := funext hx
  have hexp {k : ℕ} (z : V → Pt k) :
      r2 (fun p => ∑ i, w i*z i p) =
      ∑ i, ∑ j, w i*w j*ip (z i) (z j) := by
    unfold r2 ip
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hab : r2 a=r2 b := by
    rw [hexp,hexp]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · rw [h i hi j hj]
      · simp [hzero j hj]
    · simp [hzero i hi]
  have hb : b=0 := r2_eq_zero.mp (hab.symm.trans (r2_eq_zero.mpr ha))
  exact fun k => congrFun hb k

end
end Winter
