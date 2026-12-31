import Arc

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def Divides (E D:Denoms) : Prop := ∀ n,E.d n∣D.d n

lemma factor_nat (D E:Denoms)(he:Divides E D){i j:ℕ}(hij:i≤j) :
    (E.d j/E.d i)*(D.d j/E.d j)=(D.d i/E.d i)*(D.d j/D.d i) := by
  apply Nat.eq_of_mul_eq_mul_right (E.pos i)
  calc
    _=(D.d j/E.d j)*((E.d j/E.d i)*E.d i):=by ring
    _=D.d j:=by rw [quotient_mul E hij,Nat.div_mul_cancel (he j)]
    _=(D.d j/D.d i)*D.d i:=(quotient_mul D hij).symm
    _=(D.d i/E.d i)*(D.d j/D.d i)*E.d i:=by rw [mul_comm (D.d i/E.d i),mul_assoc,Nat.div_mul_cancel (he i)]

/-- Restriction to a common denominator subgroup, in actual circle
coordinates (no abstract duality is assumed). -/
def factor (D E:Denoms)(he:Divides E D)(x:Sol D):Sol E :=
  ⟨fun n=>(D.d n/E.d n) • coord n x,by
    intro i j hij
    change (E.d j/E.d i) • ((D.d j/E.d j) • coord j x)=(D.d i/E.d i) • coord i x
    rw [smul_smul,factor_nat D E he hij,←smul_smul,coherent x hij]⟩

lemma factor_coord (D E:Denoms)(he:Divides E D)(x:Sol D)(n:ℕ):
    coord n (factor D E he x)=(D.d n/E.d n) • coord n x:=rfl

lemma factor_cont (D E:Denoms)(he:Divides E D):Continuous (factor D E he):=by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_nsmul_T _).comp (continuous_coord D n)

lemma factor_add (D E:Denoms)(he:Divides E D)(x y:Sol D):
    factor D E he (x+y)=factor D E he x+factor D E he y:=by
  apply Subtype.ext; funext n
  change (D.d n/E.d n) • coord n (x+y)=
      (D.d n/E.d n) • coord n x+(D.d n/E.d n) • coord n y
  rw [coord_add,nsmul_add]

def factorHom (D E:Denoms)(he:Divides E D):Sol D →+ Sol E where
  toFun := factor D E he
  map_zero' := by apply Subtype.ext; funext n; change _ • (0:T)=0; simp
  map_add' := factor_add D E he

lemma factor_flow (D E:Denoms)(he:Divides E D)(t:ℝ):
    factor D E he (flow D t)=flow E t:=by
  apply Subtype.ext; funext n
  change (D.d n/E.d n) • ((t/D.d n:ℝ):T)=((t/E.d n:ℝ):T)
  rw [coe_smul]
  congr 1
  have hc:((D.d n/E.d n:ℕ):ℝ)*(E.d n:ℝ)=D.d n:=by exact_mod_cast Nat.div_mul_cancel (he n)
  field_simp [(show (D.d n:ℝ)≠0 by exact_mod_cast (D.pos n).ne'),(show (E.d n:ℝ)≠0 by exact_mod_cast (E.pos n).ne')]
  nlinarith [congrArg (fun w:ℝ=>t*w) hc]

lemma factor_surj (D E:Denoms)(he:Divides E D):Surjective (factor D E he):=by
  intro z
  have hclosed:IsClosed (range (factor D E he)) := (isCompact_range (factor_cont D E he)).isClosed
  have hsub:range (flow E)⊆range (factor D E he):=by
    rintro w ⟨t,rfl⟩
    exact ⟨flow D t,factor_flow D E he t⟩
  have h := closure_minimal hsub hclosed ((flow_dense E) z)
  exact h

def geom (b:ℕ)(hb:0<b):Denoms where
  d n:=b^n
  d0:=pow_zero _
  pos n:=pow_pos hb _
  dvd {i j} hij:=pow_dvd_pow _ hij

lemma geom_unbounded {b:ℕ}(hb:2≤b):Unbounded (geom b (by omega)):=by
  intro n
  refine ⟨n+1,?_⟩
  change n<b^(n+1)
  have H:∀ k:ℕ,k<b^(k+1):=by
    intro k
    induction k with
    | zero=>simp;omega
    | succ k ih=>
      rw [pow_succ]
      have hp : 0 < b^(k+1) := pow_pos (by omega) _
      have hmul : 2*b^(k+1) ≤ b^(k+1)*b := by simpa [mul_comm] using Nat.mul_le_mul_right (b^(k+1)) hb
      omega
  exact H n

def six := geom 6 (by norm_num)
def two := geom 2 (by norm_num)
lemma two_div_six : Divides two six := by
  intro n
  exact pow_dvd_pow_of_dvd (by decide : 2∣6) _
def sixToTwo : Sol six → Sol two := factor six two two_div_six
lemma six_to_two_formula (x:Sol six)(n:ℕ):
    coord n (sixToTwo x)=3^n • coord n x:=by
  rw [sixToTwo,factor_coord]
  change (6^n/2^n) • coord n x=3^n • coord n x
  have he:6^n/2^n=3^n:=by
    rw [show (6:ℕ)^n=3^n*2^n by rw [←mul_pow];norm_num]
    exact Nat.mul_div_cancel _ (by positivity)
  rw [he]

#print axioms factor_surj
#print axioms six_to_two_formula
end Solenoid
