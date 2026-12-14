import GeometricRoles
import Mathlib.Tactic.FieldSimp

namespace OSP.Erdos827
noncomputable section

def detTriangle (x y z : Point) : ℝ :=
  (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)

theorem circumcenter_exists (x y z : Point) (hd : detTriangle x y z ≠ 0) :
    ∃ c : Point, squareDist c x = squareDist c y ∧ squareDist c x = squareDist c z := by
  let A := y.1-x.1
  let B := y.2-x.2
  let C := z.1-x.1
  let D := z.2-x.2
  let s := (y.1^2+y.2^2-x.1^2-x.2^2)/2
  let t := (z.1^2+z.2^2-x.1^2-x.2^2)/2
  have hN : A*D-B*C≠0 := hd
  let a := (D*s-B*t)/(A*D-B*C)
  let b := (A*t-C*s)/(A*D-B*C)
  have ha : A*a+B*b=s := by
    dsimp only [a,b]
    calc
     _ = (A*(D*s-B*t)+B*(A*t-C*s))/(A*D-B*C) := by
       simp only [add_div,mul_div_assoc]
     _ = s := (div_eq_iff hN).2 (by ring)
  have hb : C*a+D*b=t := by
    dsimp only [a,b]
    calc
     _ = (C*(D*s-B*t)+D*(A*t-C*s))/(A*D-B*C) := by
       simp only [add_div,mul_div_assoc]
     _ = t := (div_eq_iff hN).2 (by ring)
  refine ⟨(a,b), ?_, ?_⟩
  · unfold squareDist
    dsimp [A,B,s] at ha
    change (a-x.1)^2+(b-x.2)^2 = (a-y.1)^2+(b-y.2)^2
    linear_combination 2*ha
  · unfold squareDist
    dsimp [C,D,t] at hb
    change (a-x.1)^2+(b-x.2)^2 = (a-z.1)^2+(b-z.2)^2
    linear_combination 2*hb

theorem circumcenter_unique (x y z c c' : Point) (hd : detTriangle x y z ≠ 0)
    (cy : squareDist c x = squareDist c y) (cz : squareDist c x = squareDist c z)
    (dy : squareDist c' x = squareDist c' y) (dz : squareDist c' x = squareDist c' z) :
    c = c' := by
  let A := y.1-x.1
  let B := y.2-x.2
  let C := z.1-x.1
  let D := z.2-x.2
  let δ := A*D-B*C
  have hN : δ≠0 := hd
  have hy : A*(c.1-c'.1)+B*(c.2-c'.2)=0 := by
    dsimp [A,B]
    unfold squareDist at cy dy
    linear_combination (cy-dy)/2
  have hz : C*(c.1-c'.1)+D*(c.2-c'.2)=0 := by
    dsimp [C,D]
    unfold squareDist at cz dz
    linear_combination (cz-dz)/2
  have h1 : δ*(c.1-c'.1)=0 := by unfold δ; linear_combination D*hy-B*hz
  have h2 : δ*(c.2-c'.2)=0 := by unfold δ; linear_combination A*hz-C*hy
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hN))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hN))

variable {n : ℕ}

def isCircle (p : Fin n → Point) (T : Finset (Fin n)) (c : Point) (r : ℝ) :=
  ∀ i ∈ T, squareDist c (p i) = r

noncomputable def actualRadiusSq (p : Fin n → Point) (T : Finset (Fin n)) : ℝ := by
  classical
  exact if E : ∃ r, ∃ c, isCircle p T c r then Classical.choose E else 0

theorem radius_is_derived (p : Fin n → Point)
    (noncol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → detTriangle (p i) (p j) (p k) ≠ 0)
    (x a b : Fin n) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    ∃ c, squareDist c (p x) = actualRadiusSq p {x,a,b}
      ∧ squareDist c (p a) = actualRadiusSq p {x,a,b}
      ∧ squareDist c (p b) = actualRadiusSq p {x,a,b} := by
  classical
  obtain ⟨c,ha,hb⟩ := circumcenter_exists (p x) (p a) (p b) (noncol x a b hxa hxb hab)
  have hE : ∃ r, ∃ c, isCircle p {x,a,b} c r := by
    refine ⟨squareDist c (p x),c,?_⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rfl
    · exact ha.symm
    · exact hb.symm
  unfold actualRadiusSq
  rw [dif_pos hE]
  obtain ⟨C,hC⟩ := Classical.choose_spec hE
  exact ⟨C,hC x (by simp),hC a (by simp),hC b (by simp)⟩

theorem concrete_geometric_six_roles (p : Fin n → Point)
    (inj : Function.Injective p)
    (noncol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → detTriangle (p i) (p j) (p k) ≠ 0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card ≤ 3)
    (S : Finset (Fin 6 → Fin n)) (H : ∀ x ∈ S, hasDisjointRadiusCollision (actualRadiusSq p) x)
    (I : Finset (Fin 6)) (k : Fin 6) (hk : k ∉ I) (a : Fin 6 → Fin n)
    (fixed : ∀ x ∈ S, ∀ i ∈ I, x i = a i) :
    S.card ≤ 2*n^(6-(I.card+1)) :=
  geometric_six_roles p inj (actualRadiusSq p) (radius_is_derived p noncol) noFour S H I k hk a fixed

#print axioms circumcenter_unique
#print axioms concrete_geometric_six_roles
end
end OSP.Erdos827
