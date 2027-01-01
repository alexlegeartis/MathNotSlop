import InitialCertificate

namespace MR
open Set
open scoped BigOperators
noncomputable section

lemma generator_closed_height (a:ℕ) (ha:a∈gens4) (r:R) :
    row 0 (res (r.val+a))≤row 0 r+(r.val+a)/77:=by
  simp [gens4] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact closed77 r
  · exact closed80 r
  · exact closed140 r
  · exact closed245 r

lemma add_generator_height (a:ℕ) (ha:a∈gens4) (n:ℕ) (hn:row 0 (res n)≤n/77) :
    row 0 (res (n+a))≤(n+a)/77 := by
  have E:n+a=(res n).val+a+77*(n/77):=by
    simp [res_val]
    omega
  have Er:res (n+a)=res ((res n).val+a):=by
    apply Fin.ext
    rw [E]
    change (((res n).val+a)+77*(n/77))%77=((res n).val+a)%77
    omega
  have Eq:(n+a)/77=((res n).val+a)/77+n/77:=by
    rw [E]
    omega
  have C:=generator_closed_height a ha (res n)
  rw [Er,Eq]
  omega

lemma add_S_height (a:ℕ) (ha:a∈S) :
    ∀ n:ℕ,row 0 (res n)≤n/77 → row 0 (res (n+a))≤(n+a)/77:=by
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx=>exact add_generator_height x hx
  | zero=>simp
  | add x y hx hy ihx ihy=>
    intro n hn
    rw [← Nat.add_assoc]
    exact ihy _ (ihx _ hn)

lemma representative_mem (r:R) : r.val+77*row 0 r∈S:=
  (mem_S_iff _).mpr ⟨0,witB r,witC r,witD r,by simpa using initial_witness r⟩

theorem initial_repr : Repr S (row 0) := by
  intro n
  constructor
  · intro hn
    have H0:row 0 (res 0)≤0/77:=by simp [res_zero,initial_zero]
    simpa using add_S_height n hn 0 H0
  · intro hn
    have Hrep:=representative_mem (res n)
    have Hmult:77*(n/77-row 0 (res n))∈S:=
      gen_mul_mem (G:=gens4) (by simp [gens4]) _
    have E:n=(res n).val+77*row 0 (res n)+77*(n/77-row 0 (res n)):=by
      simp only [res_val]
      omega
    rw [E]
    exact S.add_mem Hrep Hmult

def Frobenius (T:AddSubmonoid ℕ) (F:ℕ) : Prop :=
  F∉T ∧ ∀ n:ℕ,F<n→n∈T

def Numerical (T:AddSubmonoid ℕ) : Prop := ∃ c:ℕ,∀ n:ℕ,c≤n→n∈T

def Symmetric (T:AddSubmonoid ℕ) : Prop :=
  ∃ F:ℕ,Frobenius T F ∧ ∀ n:ℕ,n≤F→(n∈T ↔ F-n∉T)

lemma S_Frobenius : Frobenius S 1383 := by
  refine ⟨fun H=>gap_1383 ((initial_repr _).mp H),?_⟩
  intro n hn
  rw [initial_repr n]
  by_contra H
  have Hb:=initial_gap_bound (res n)
  simp only [res_val] at Hb
  omega

lemma S_numerical : Numerical S := ⟨1384,fun n hn=>S_Frobenius.2 n (by omega)⟩

/-- Reflection of residue heights proves all the symmetry conditions at once. -/
lemma S_reflection (n:ℕ) (hn:n≤1383) : n∈S ↔ 1383-n∉S := by
  let r:=res n
  have Eq:1383-n=(1383-r.val)-77*(n/77):=by
    simp [r,res_val]
    omega
  have Hr:r.val≤76:=by have :=r.isLt;omega
  have Hb:77*(n/77)≤1383-r.val:=by
    simp [r,res_val]
    omega
  have Er:res (1383-n)=res (1383-r.val):=by
    rw [Eq]
    apply Fin.ext
    change (1383-r.val-77*(n/77))%77=(1383-r.val)%77
    omega
  have Ediv:(1383-n)/77=(1383-r.val)/77-n/77:=by
    rw [Eq]
    omega
  have H:=symmetry_heights r
  have Hq:n/77≤(1383-r.val)/77:=by omega
  rw [initial_repr n,initial_repr (1383-n),Er,Ediv]
  change row 0 r≤n/77 ↔ ¬ row 0 (res (1383-r.val))≤(1383-r.val)/77-n/77
  omega

theorem S_symmetric : Symmetric S := ⟨1383,S_Frobenius,S_reflection⟩

/-- Literal source symmetry bijection s ↦ F−s. -/
def reflection_equiv {T:AddSubmonoid ℕ} (F:ℕ) (HF:Frobenius T F)
    (H:∀ n:ℕ,n≤F→(n∈T ↔ F-n∉T)) :
    {n:ℕ // n∈T ∧ n≤F} ≃ {n:ℕ // n∉T} where
  toFun n:=⟨F-n.val,(H n.val n.property.2).mp n.property.1⟩
  invFun n:=⟨F-n.val,by
    have hn:n.val≤F:=by
      by_contra hn
      exact n.property (HF.2 n.val (by omega))
    refine ⟨?_,by omega⟩
    apply (H (F-n.val) (by omega)).mpr
    rw [show F-(F-n.val)=n.val by omega]; exact n.property⟩
  left_inv n:=by
    apply Subtype.ext
    change F-(F-n.val)=n.val
    have hn:=n.property.2
    omega
  right_inv n:=by
    have hn:n.val≤F:=by
      by_contra hn
      exact n.property (HF.2 n.val (by omega))
    apply Subtype.ext
    change F-(F-n.val)=n.val
    omega

def S_reflection_equiv := reflection_equiv 1383 S_Frobenius S_reflection

lemma source_F_value : (-140:ℤ)+3*245+4*77+6*80=1383 := by decide

end
end MR

