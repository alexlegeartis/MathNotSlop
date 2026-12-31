import Budget
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial Classical
open scoped BigOperators
namespace CMP

/-- Straight-line rational expression tree. Counting a copied subtree
rather than sharing it gives a conservative, explicit arithmetic count. -/
inductive RExpr where
  | atom : ℚ→RExpr
  | add : RExpr→RExpr→RExpr
  | sub : RExpr→RExpr→RExpr
  | mul : RExpr→RExpr→RExpr
  | div : RExpr→RExpr→RExpr
  | neg : RExpr→RExpr
  | abs : RExpr→RExpr
  | max : RExpr→RExpr→RExpr

def RExpr.eval : RExpr→ℚ
  | .atom q=>q
  | .add x y=>x.eval+y.eval
  | .sub x y=>x.eval-y.eval
  | .mul x y=>x.eval*y.eval
  | .div x y=>x.eval/y.eval
  | .neg x=>-x.eval
  | .abs x=>|x.eval|
  | .max x y=>Max.max x.eval y.eval

def RExpr.size : RExpr→ℕ
  | .atom _=>1
  | .add x y | .sub x y | .mul x y | .div x y | .max x y=>x.size+y.size+1
  | .neg x | .abs x=>x.size+1

def RExpr.Leaves (B:ℕ) : RExpr→Prop
  | .atom q=>Fits q B
  | .add x y | .sub x y | .mul x y | .div x y | .max x y=>x.Leaves B ∧ y.Leaves B
  | .neg x | .abs x=>x.Leaves B

lemma RExpr.eval_fits (e:RExpr) (B:ℕ) (h:e.Leaves B) :
    Fits e.eval (e.size*(B+1)) := by
  induction e with
  | atom q=>exact h.mono (by simp [RExpr.size])
  | add x y ix iy=>
    have h1:=(ix h.1).add (iy h.2)
    exact h1.mono (by simp [RExpr.size,Nat.add_mul] <;> omega)
  | sub x y ix iy=>
    have h1:=(ix h.1).sub (iy h.2)
    exact h1.mono (by simp [RExpr.size,Nat.add_mul] <;> omega)
  | mul x y ix iy=>
    have h1:=(ix h.1).mul (iy h.2)
    exact h1.mono (by simp [RExpr.size,Nat.add_mul] <;> omega)
  | div x y ix iy=>
    have h1:=(ix h.1).div (iy h.2)
    exact h1.mono (by simp [RExpr.size,Nat.add_mul] <;> omega)
  | neg x ix=>exact (ix h).neg.mono (by simp [RExpr.size,Nat.add_mul])
  | abs x ix=>exact (ix h).abs.mono (by simp [RExpr.size,Nat.add_mul])
  | max x y ix iy=>
    change Fits (Max.max x.eval y.eval) _
    rcases le_total x.eval y.eval with hxy|hyx
    · rw [max_eq_right hxy]
      exact (iy h.2).mono (by simp [RExpr.size,Nat.add_mul] <;> omega)
    · rw [max_eq_left hyx]
      exact (ix h.1).mono (by simp [RExpr.size,Nat.add_mul] <;> omega)

def RExpr.cost (op:Budget) (B:ℕ) (e:RExpr) : ℕ :=
    match e with
    | .atom _=>op.eval (B+1)
    | .add x y | .sub x y | .mul x y | .div x y | .max x y=>
      x.cost op B+y.cost op B+op.eval (e.size*(B+1))
    | .neg x | .abs x=>x.cost op B+op.eval (e.size*(B+1))

/-- Sum of primitive charge bounds; at every node the arithmetic operands and
result fit in the displayed bound by the preceding induction. -/
lemma RExpr.cost_bound (op:Budget) (B:ℕ) (e:RExpr) :
    e.cost op B  ≤  e.size*op.eval (e.size*(B+1)) := by
  induction e with
  | atom q=>simp [RExpr.cost,RExpr.size]
  | add x y ix iy | sub x y ix iy | mul x y ix iy | div x y ix iy | max x y ix iy =>
    simp only [RExpr.cost,RExpr.size]
    have hx:x.size*(B+1) ≤ (x.size+y.size+1)*(B+1):=Nat.mul_le_mul_right _ (by omega)
    have hy:y.size*(B+1) ≤ (x.size+y.size+1)*(B+1):=Nat.mul_le_mul_right _ (by omega)
    have h1:=ix.trans (Nat.mul_le_mul_left _ (op.monotone hx))
    have h2:=iy.trans (Nat.mul_le_mul_left _ (op.monotone hy))
    calc
      _ ≤ x.size*op.eval ((x.size+y.size+1)*(B+1))+y.size*op.eval ((x.size+y.size+1)*(B+1))+op.eval ((x.size+y.size+1)*(B+1)) :=
        Nat.add_le_add_right (Nat.add_le_add h1 h2) _
      _ = _ := by ring
  | neg x ix | abs x ix =>
    simp only [RExpr.cost,RExpr.size]
    have hx:x.size*(B+1) ≤ (x.size+1)*(B+1):=Nat.mul_le_mul_right _ (by omega)
    have h1:=ix.trans (Nat.mul_le_mul_left _ (op.monotone hx))
    calc
      _ ≤ x.size*op.eval ((x.size+1)*(B+1))+op.eval ((x.size+1)*(B+1)) := Nat.add_le_add_right h1 _
      _ = _ := by ring

def rsum : List RExpr→RExpr
  | []=>.atom 0
  | e::l=>.add e (rsum l)
def rprod : List RExpr→RExpr
  | []=>.atom 1
  | e::l=>.mul e (rprod l)
def rpow (e:RExpr) (n:ℕ) : RExpr := rprod (List.replicate n e)

@[simp] lemma rsum_eval (l:List RExpr) : (rsum l).eval=(l.map RExpr.eval).sum := by
  induction l with
  | nil=>rfl
  | cons e l ih=>simp [rsum,RExpr.eval,ih]
@[simp] lemma rprod_eval (l:List RExpr) : (rprod l).eval=(l.map RExpr.eval).prod := by
  induction l with
  | nil=>rfl
  | cons e l ih=>simp [rprod,RExpr.eval,ih]
@[simp] lemma rpow_eval (e:RExpr) (p:ℕ) : (rpow e p).eval=e.eval^p := by
  simp [rpow]

lemma rsum_size (l:List RExpr) (w:ℕ) (h:∀ e∈l,e.size ≤ w) :
    (rsum l).size ≤ l.length*(w+1)+1 := by
  induction l with
  | nil=>simp [rsum,RExpr.size]
  | cons e l ih=>
    have he:=h e (by simp)
    have hl:=ih (fun u hu=>h u (by simp [hu]))
    simp only [rsum,RExpr.size,List.length_cons,Nat.succ_mul]
    omega
lemma rprod_size (l:List RExpr) (w:ℕ) (h:∀ e∈l,e.size ≤ w) :
    (rprod l).size ≤ l.length*(w+1)+1 := by
  induction l with
  | nil=>simp [rprod,RExpr.size]
  | cons e l ih=>
    have he:=h e (by simp)
    have hl:=ih (fun u hu=>h u (by simp [hu]))
    simp only [rprod,RExpr.size,List.length_cons,Nat.succ_mul]
    omega
lemma rpow_size (e:RExpr) (p:ℕ) : (rpow e p).size ≤ p*(e.size+1)+1 := by
  unfold rpow
  simpa using rprod_size (List.replicate p e) e.size (fun u hu=>by
    have he:=List.eq_of_mem_replicate hu
    simp [he])

lemma rsum_leaves (B:ℕ) (l:List RExpr) (h:∀ e∈l,e.Leaves B) :
    (rsum l).Leaves B := by
  induction l with
  | nil=>exact fits_zero.mono (Nat.zero_le _)
  | cons e l ih=>exact ⟨h e (by simp),ih (fun u hu=>h u (by simp [hu]))⟩
lemma rprod_leaves (B:ℕ) (l:List RExpr) (h:∀ e∈l,e.Leaves B) :
    (rprod l).Leaves B := by
  induction l with
  | nil=>exact fits_one.mono (Nat.zero_le _)
  | cons e l ih=>exact ⟨h e (by simp),ih (fun u hu=>h u (by simp [hu]))⟩
lemma rpow_leaves {B:ℕ} {e:RExpr} (h:e.Leaves B) (p:ℕ) : (rpow e p).Leaves B := by
  exact rprod_leaves B _ (fun u hu=>by simpa [List.eq_of_mem_replicate hu] using h)

def exprSum {n:ℕ} (f:Fin n→RExpr) : RExpr := rsum (List.ofFn f)
def exprProd {n:ℕ} (f:Fin n→RExpr) : RExpr := rprod (List.ofFn f)

lemma exprSum_eval {n:ℕ} (f:Fin n→RExpr) : (exprSum f).eval=∑ i,(f i).eval := by
  simp [exprSum,List.map_ofFn,List.sum_ofFn,Function.comp_def]
lemma exprProd_eval {n:ℕ} (f:Fin n→RExpr) : (exprProd f).eval=∏ i,(f i).eval := by
  simp [exprProd,List.map_ofFn,List.prod_ofFn,Function.comp_def]

lemma exprSum_size {n w:ℕ} (f:Fin n→RExpr) (h:∀ i,(f i).size ≤ w) :
    (exprSum f).size ≤ n*(w+1)+1 := by
  unfold exprSum
  simpa using rsum_size (List.ofFn f) w (fun e he=>by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
    exact h i)
lemma exprProd_size {n w:ℕ} (f:Fin n→RExpr) (h:∀ i,(f i).size ≤ w) :
    (exprProd f).size ≤ n*(w+1)+1 := by
  unfold exprProd
  simpa using rprod_size (List.ofFn f) w (fun e he=>by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
    exact h i)
lemma exprSum_leaves {n B:ℕ} (f:Fin n→RExpr) (h:∀ i,(f i).Leaves B) :
    (exprSum f).Leaves B := by
  exact rsum_leaves B _ (fun e he=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he; exact h i)
lemma exprProd_leaves {n B:ℕ} (f:Fin n→RExpr) (h:∀ i,(f i).Leaves B) :
    (exprProd f).Leaves B := by
  exact rprod_leaves B _ (fun e he=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he; exact h i)

def exprD {m k:ℕ} (x:QV (m+k)) (i:Fin m) (j:Fin (m+k)) : RExpr :=
  if window i j then .div (.sub (.atom (x (right i))) (.atom (x (left i))))
    (exprProd (fun l=>if window i l ∧ l≠j then .sub (.atom (x j)) (.atom (x l)) else .atom 1))
  else .atom 0

lemma exprD_eval {m k:ℕ} (x:QV (m+k)) (i:Fin m) (j:Fin (m+k)) :
    (exprD x i j).eval=D x i j := by
  unfold exprD
  rw [D_formula]
  split
  · simp only [RExpr.eval,exprProd_eval]
    congr 1
    unfold denom
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro l hl
    split <;> rfl
  · rfl

def dOps (n:ℕ):ℕ := 4*n+5
lemma exprD_size {m k:ℕ} (x:QV (m+k)) (i:Fin m) (j:Fin (m+k)) :
    (exprD x i j).size ≤ dOps (m+k) := by
  unfold exprD dOps
  split
  · have hb:=exprProd_size (fun l:Fin (m+k)=>if window i l ∧ l≠j then
      RExpr.sub (.atom (x j)) (.atom (x l)) else .atom 1) (w:=3) (fun l=>by split <;> simp [RExpr.size])
    simp only [RExpr.size]
    exact (Nat.add_le_add_left (Nat.add_le_add_right hb 1) 3).trans (by ring_nf; omega)
  · simp [RExpr.size]
lemma exprD_leaves {m k B:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) (i:Fin m) (j:Fin (m+k)) :
    (exprD x i j).Leaves B := by
  unfold exprD
  split
  · refine ⟨⟨hx _,hx _⟩,exprProd_leaves _ (fun l=>?_)⟩
    split
    · exact ⟨hx _,hx _⟩
    · exact fits_one.mono (Nat.zero_le _)
  · exact fits_zero.mono (Nat.zero_le _)

def exprDot {n:ℕ} (v w:Fin n→RExpr) : RExpr :=
  exprSum (fun j=>.mul (v j) (w j))
lemma exprDot_eval {n:ℕ} (v w:Fin n→RExpr) :
    (exprDot v w).eval=∑ j,(v j).eval*(w j).eval := by
  rw [exprDot,exprSum_eval]; rfl
lemma exprDot_size {n A B:ℕ} (v w:Fin n→RExpr)
    (hv:∀ j,(v j).size ≤ A) (hw:∀ j,(w j).size ≤ B) :
    (exprDot v w).size ≤ n*(A+B+2)+1 := by
  exact exprSum_size _ (fun j=>by
    simp only [RExpr.size]
    have h1:=hv j
    have h2:=hw j
    omega)
lemma exprDot_leaves {n B:ℕ} (v w:Fin n→RExpr) (hv:∀ j,(v j).Leaves B) (hw:∀ j,(w j).Leaves B) :
    (exprDot v w).Leaves B := exprSum_leaves _ (fun j=>⟨hv j,hw j⟩)

def exprU {m k:ℕ} (x:QV (m+k)) : RExpr :=
  .add (.atom 1) (exprSum (fun i=>exprSum (fun j=>.abs (exprD x i j))))
lemma exprU_eval {m k:ℕ} (x:QV (m+k)) : (exprU x).eval=Uq x := by
  simp [exprU,RExpr.eval,exprSum_eval,Uq,exprD_eval]
def uOps (m n:ℕ):ℕ := m*(n*(dOps n+2)+2)+3
lemma exprU_size {m k:ℕ} (x:QV (m+k)) : (exprU x).size ≤ uOps m (m+k) := by
  have hb:=exprSum_size (fun i:Fin m=>exprSum (fun j:Fin (m+k)=>RExpr.abs (exprD x i j)))
    (w:=(m+k)*(dOps (m+k)+2)+1) (fun i=>exprSum_size _ (fun j=>by
      simp only [RExpr.size]; have h:=exprD_size x i j; omega))
  unfold uOps exprU
  simp only [RExpr.size]
  have he:m*((m+k)*(dOps (m+k)+2)+1+1)=m*((m+k)*(dOps (m+k)+2)+2):=by ring
  rw [he] at hb
  omega
lemma exprU_leaves {m k B:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B) :
    (exprU x).Leaves B :=
  ⟨fits_one.mono (Nat.zero_le _),exprSum_leaves _ (fun i=>exprSum_leaves _ (fun j=>exprD_leaves hx i j))⟩

def exprPieceCoeff {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) (r:ℕ) : RExpr :=
  exprSum (fun i=>exprSum (fun j=>
    .mul (.mul (.atom (a i)) (exprD x i j))
      (if (l:ℕ)<(j:ℕ) then
        .mul (.mul (rpow (.atom (-1)) (k-1)) (rpow (.neg (.atom (x j))) (k-1-r)))
          (.atom (((k-1).choose r):ℚ)) else .atom 0)))

lemma exprPieceCoeff_eval {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) (r:ℕ) :
    (exprPieceCoeff x a l r).eval=(piece x a l).coeff r := by
  unfold exprPieceCoeff piece
  rw [exprSum_eval,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [exprSum_eval,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.coeff_C_mul]
  simp only [RExpr.eval,exprD_eval]
  congr 1
  unfold truncPoly
  split
  · simp only [RExpr.eval,rpow_eval]
    have he:(Polynomial.C (x j)-Polynomial.X:ℚ[X])=Polynomial.C (-1)*(Polynomial.X+Polynomial.C (-(x j))) := by
      simp [sub_eq_add_neg,neg_add,add_comm]
    rw [he,mul_pow,←Polynomial.C_pow,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
    ring
  · simp [RExpr.eval]

def pieceOps (m k:ℕ):ℕ :=
  m*((m+k)*(dOps (m+k)+5*k+10)+2)+1

lemma exprPieceCoeff_size {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) (r:ℕ) :
    (exprPieceCoeff x a l r).size ≤ pieceOps m k := by
  unfold exprPieceCoeff pieceOps
  apply exprSum_size
  intro i
  apply exprSum_size
  intro j
  simp only [RExpr.size]
  have hd:=exprD_size x i j
  split
  · simp only [RExpr.size]
    have h1:=rpow_size (.atom (-1)) (k-1)
    have h2:=rpow_size (.neg (.atom (x j))) (k-1-r)
    simp [RExpr.size] at h1 h2
    omega
  · simp [RExpr.size]; omega

lemma exprPieceCoeff_leaves {m k B C s:ℕ} {x:QV (m+k)} (hx:∀ j,Fits (x j) B)
    {a:QV m} (ha:∀ i,Fits (a i) C) (hB:B ≤ s) (hC:C ≤ s) (hk:k ≤ s)
    (l:Fin (m+k-1)) (r:ℕ) : (exprPieceCoeff x a l r).Leaves s := by
  unfold exprPieceCoeff
  apply exprSum_leaves
  intro i
  apply exprSum_leaves
  intro j
  refine ⟨⟨(ha i).mono hC,exprD_leaves (fun u=>(hx u).mono hB) i j⟩,?_⟩
  split
  · refine ⟨⟨rpow_leaves (e:=.atom (-1)) (fits_one.neg.mono (Nat.zero_le _)) _,rpow_leaves (e:=.neg (.atom (x j))) ((hx j).mono hB) _⟩,?_⟩
    exact (fits_nat_bound _ _ (Nat.choose_le_two_pow _ _)).mono (by omega)
  · exact fits_zero.mono (Nat.zero_le _)

#print axioms exprD_eval
#print axioms exprPieceCoeff_eval
#print axioms exprPieceCoeff_size
#print axioms RExpr.eval_fits
#print axioms RExpr.cost_bound
end CMP
