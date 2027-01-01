import Dir
namespace CubeFacet
noncomputable section

def mk4 (x y z t : ℝ) : V := ![x,y,z,t]
@[simp] lemma mk4_0 (x y z t : ℝ) : mk4 x y z t 0=x := rfl
@[simp] lemma mk4_1 (x y z t : ℝ) : mk4 x y z t 1=y := rfl
@[simp] lemma mk4_2 (x y z t : ℝ) : mk4 x y z t 2=z := rfl
@[simp] lemma mk4_3 (x y z t : ℝ) : mk4 x y z t 3=t := rfl

lemma fin4_cases (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
lemma fin7_cases (j : Fin 7) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by fin_cases j <;> decide


def A₀ : Fin 7 → V :=
  ![![0,0,0,-1], ![2,0,1,1], ![0,2,0,1], ![-2,0,0,1],
    ![0,-2,0,1], ![0,0,1,0], ![0,0,-1,0]]
def b₀ : Fin 7 → ℝ := fun _ => 1
def P₀ : Set V := Poly A₀ b₀

@[simp] lemma A00 (x : V) : Eval (A₀ 0) x = -x 3 := by simp [A₀,Eval,Fin.sum_univ_succ]
@[simp] lemma A01 (x : V) : Eval (A₀ 1) x = 2*x 0+x 2+x 3 := by
  simp [A₀,Eval,Fin.sum_univ_succ]
  ring
@[simp] lemma A02 (x : V) : Eval (A₀ 2) x = 2*x 1+x 3 := by simp [A₀,Eval,Fin.sum_univ_succ]
@[simp] lemma A03 (x : V) : Eval (A₀ 3) x = -2*x 0+x 3 := by simp [A₀,Eval,Fin.sum_univ_succ]
@[simp] lemma A04 (x : V) : Eval (A₀ 4) x = -2*x 1+x 3 := by simp [A₀,Eval,Fin.sum_univ_succ]
@[simp] lemma A05 (x : V) : Eval (A₀ 5) x = x 2 := by simp [A₀,Eval,Fin.sum_univ_succ]
@[simp] lemma A06 (x : V) : Eval (A₀ 6) x = -x 2 := by simp [A₀,Eval,Fin.sum_univ_succ]

lemma memP (x : V) : x∈P₀ ↔ -1≤x 3 ∧ 2*x 0+x 2+x 3≤1 ∧
    2*x 1+x 3≤1 ∧ -2*x 0+x 3≤1 ∧ -2*x 1+x 3≤1 ∧ x 2≤1 ∧ -1≤x 2 := by
  change x∈Poly A₀ b₀ ↔ _
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    simp [b₀] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith,h1,h2,by linarith,by linarith,h5,by linarith⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ i
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b₀] <;> linarith

lemma P_bounded : Bounded A₀ b₀ := by
  refine ⟨2,by norm_num,?_⟩
  intro x hx j
  have H := (memP x).mp hx
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := H
  have ht : x 3≤1 := by linarith only [h2,h4]
  rw [abs_le]
  rcases fin4_cases j with rfl|rfl|rfl|rfl <;> constructor <;> linarith

lemma P_interior : StrictInterior A₀ b₀ := by
  refine ⟨0,fun i => ?_⟩
  rw [eval_zero]
  norm_num [b₀]

def facetWitness (i : Fin 7) : V :=
  match i.val with
  | 0 => mk4 0 0 0 (-1)
  | 1 => mk4 (1/2) 0 0 0
  | 2 => mk4 0 (1/2) 0 0
  | 3 => mk4 (-1/2) 0 0 0
  | 4 => mk4 0 (-1/2) 0 0
  | 5 => mk4 0 0 1 (-1/2)
  | _ => mk4 0 0 (-1) 0

lemma P_facets : FacetWitness A₀ b₀ := by
  intro i
  refine ⟨facetWitness i,?_,?_⟩
  · rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [facetWitness,b₀]
  · intro j hj
    rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases fin7_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try (exfalso; exact hj rfl)
    all_goals norm_num [facetWitness,b₀]

-- Tiny combinatorial count lemma independent of real coordinates:
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma card_pattern : ∀ s : Finset (Fin 7),
    ¬ ((5:Fin 7)∈s ∧ 6∈s) →
    (0∈s → ¬(1∈s ∧ 3∈s) ∧ ¬(2∈s ∧ 4∈s)) →
    (1∈s ∧ 2∈s ∧ 3∈s ∧ 4∈s → 5∉s ∧ 6∉s) →
    s.card≤4 := by decide

lemma P_active_le {x : V} (hx : x∈P₀) : (active A₀ b₀ x).card≤4 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := (memP x).mp hx
  apply card_pattern
  · rintro ⟨ha,hb⟩
    simp [b₀] at ha hb
    linarith
  · intro hv
    simp [b₀] at hv
    constructor
    · rintro ⟨ha,hb⟩
      simp [b₀] at ha hb
      linarith
    · rintro ⟨ha,hb⟩
      simp [b₀] at ha hb
      linarith
  · rintro ⟨ha,hb,hc,hd⟩
    simp [b₀] at ha hb hc hd ⊢
    constructor <;> linarith

lemma P_simple : Simple A₀ b₀ := by
  intro x hx
  exact le_antisymm (P_active_le hx.1) (active_ge hx)

def apex : V := mk4 0 0 0 1

lemma apex_mem : apex∈P₀ := by
  rw [memP]
  norm_num [apex]

lemma apex_active (i : Fin 7) :
    i∈active A₀ b₀ apex ↔ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  rcases fin7_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [apex,b₀] <;> decide

lemma apex_vertex : Vertex A₀ b₀ apex := by
  apply vertex_of_active_unique apex_mem
  intro p hp hact
  have h1 := hact 1 (by norm_num [apex,b₀])
  have h2 := hact 2 (by norm_num [apex,b₀])
  have h3 := hact 3 (by norm_num [apex,b₀])
  have h4 := hact 4 (by norm_num [apex,b₀])
  simp [b₀] at h1 h2 h3 h4
  funext j
  rcases fin4_cases j with rfl|rfl|rfl|rfl <;> simp [apex] <;> linarith

lemma F_coord (x : V) : x∈FaceAt A₀ b₀ 0 ↔
    x 3= -1 ∧ -1≤x 0 ∧ x 0≤1-x 2/2 ∧ -1≤x 1 ∧ x 1≤1 ∧ -1≤x 2 ∧ x 2≤1 := by
  change (x∈P₀ ∧ Eval (A₀ 0) x=b₀ 0) ↔ _
  simp [memP,b₀]
  constructor
  · rintro ⟨⟨he,h1,h2,h3,h4,h5,h6⟩,h0⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,h6,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith,by linarith,h6,h5⟩,by linarith⟩

end
end CubeFacet
