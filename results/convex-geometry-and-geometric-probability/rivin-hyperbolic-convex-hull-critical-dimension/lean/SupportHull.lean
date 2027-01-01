import Klein
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

namespace RH
open Set
open scoped BigOperators

lemma dotV_add_right {m:ℕ} (a b c:V m) : dotV a (b+c)=dotV a b+dotV a c:=by
  unfold dotV
  simp [mul_add,Finset.sum_add_distrib]
lemma dot_add_right {m:ℕ} (a b c:X m) : dot a (b+c)=dot a b+dot a c:=by
  unfold dot
  change dotV a.1 (b.1+c.1)+dotV a.2 (b.2+c.2)=_
  rw [dotV_add_right,dotV_add_right]
  ring

def dotHLinear {m:ℕ} (w:H m) : H m→ₗ[ℝ] ℝ where
  toFun := dotH w
  map_add' := by
    intro a b
    change dot w.1 (a.1+b.1)+w.2*(a.2+b.2)=dot w.1 a.1+w.2*a.2+(dot w.1 b.1+w.2*b.2)
    rw [dot_add_right];ring
  map_smul' := by
    intro r a
    change dot w.1 (r • a.1)+w.2*(r*a.2)=r*(dot w.1 a.1+w.2*a.2)
    rw [dot_smul_right];ring

lemma continuous_dotH {m:ℕ} (w:H m) : Continuous (dotH w):=by
  unfold dotH dot dotV
  fun_prop

def htang {m:ℕ} (i:Fin m) : H m := (tang i,0)
def hnormal {m:ℕ} (i:Fin m) : H m := (normal i,0)
def hnorth (m:ℕ) : H m := (0,1)

lemma fst_sum' {ι A B:Type*} [Fintype ι] [AddCommMonoid A] [AddCommMonoid B]
    (f:ι→A×B) : (∑ i,f i).1=∑ i,(f i).1:=
  map_sum (AddMonoidHom.fst A B) f Finset.univ
lemma snd_sum' {ι A B:Type*} [Fintype ι] [AddCommMonoid A] [AddCommMonoid B]
    (f:ι→A×B) : (∑ i,f i).2=∑ i,(f i).2:=
  map_sum (AddMonoidHom.snd A B) f Finset.univ

lemma coord_expand {m:ℕ} (p:H m) :
  (∑ i:Fin m,p.1.1 i • htang i)+(∑ i:Fin m,p.1.2 i • hnormal i)+p.2 • hnorth m=p:=by
  classical
  apply Prod.ext
  · apply Prod.ext
    · funext j
      simp [htang,hnormal,hnorth,tang,normal,fst_sum',snd_sum',Finset.sum_apply,e,Finset.sum_ite_eq']
    · funext j
      simp [htang,hnormal,hnorth,tang,normal,fst_sum',snd_sum',Finset.sum_apply,e,Finset.sum_ite_eq']
  · simp [htang,hnormal,hnorth,snd_sum']

lemma linear_functional_dot {m:ℕ} (L:H m→L[ℝ]ℝ) :
    ∃ w:H m,∀ x,L x=dotH w x:=by
  let w:H m:=((fun i=>L (htang i),fun i=>L (hnormal i)),L (hnorth m))
  refine ⟨w,?_⟩
  intro x
  nth_rw 1 [←coord_expand x]
  simp only [map_add,map_sum,map_smul,smul_eq_mul]
  unfold dotH dot dotV w
  dsimp only
  have E1: (∑ i:Fin m,x.1.1 i*L (htang i))=∑ i:Fin m,L (htang i)*x.1.1 i:=by apply Finset.sum_congr rfl;intro i hi;ring
  have E2: (∑ i:Fin m,x.1.2 i*L (hnormal i))=∑ i:Fin m,L (hnormal i)*x.1.2 i:=by apply Finset.sum_congr rfl;intro i hi;ring
  rw [E1,E2]
  ring

def supportHull {m:ℕ} (S:Set (H m)) : Set (H m) :=
  {z|∀ (w:H m) (b:ℝ),(∀ s∈S,dotH w s≤b)→dotH w z≤b}

/-- Kernel-checked Euclidean separation: the intersection of all closed
    linear halfspaces containing S is exactly its closed convex hull. -/
theorem supportHull_eq {m:ℕ} (S:Set (H m)) :
    supportHull S=closure (convexHull ℝ S):=by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨L,u,hl,hu⟩:=geometric_hahn_banach_closed_point
      ((convex_convexHull ℝ S).closure) isClosed_closure hn
    obtain ⟨w,hw⟩:=linear_functional_dot L
    have H:∀ s∈S,dotH w s≤u:=by
      intro s hs
      rw [←hw]
      exact (hl s (subset_closure (subset_convexHull ℝ S hs))).le
    have Hx:=hx w u H
    rw [←hw] at Hx
    exact (not_lt_of_ge Hx) hu
  · intro hx w b h
    let T:Set (H m):={z|dotH w z≤b}
    have hc:Convex ℝ T:=(convex_Iic b).linear_preimage (dotHLinear w)
    have hcl:IsClosed T:=isClosed_le (continuous_dotH w) continuous_const
    have hS:S⊆T:=fun y hy=>h y hy
    exact closure_minimal (convexHull_min hS hc) hcl hx

theorem klein_closedConvexHull {m:ℕ} (S:Set (H m)) :
    kleinHull S=openBallK m∩closure (convexHull ℝ S):=by
  rw [←supportHull_eq]
  rfl

end RH
