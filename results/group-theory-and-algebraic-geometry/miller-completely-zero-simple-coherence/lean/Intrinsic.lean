import Regular

namespace Miller
universe u
variable (M : Type u) [Monoid M]

/-- Every monoid S^1 has its original semigroup as the whole monoid
if the identity was already present, or as the complement of the new
identity otherwise. The zero is in the original semigroup and absorbing. -/
structure CoreData (M : Type u) [Monoid M] where
  zero : M
  zero_mul : ∀ t : M,zero*t=zero
  mul_zero : ∀ t : M,t*zero=zero
  newTop : Prop
  zero_core : ¬(newTop ∧ zero=1)
  no_top : newTop → ∀ a t : M,a≠1 → a*t≠1

variable {M}
def CoreData.carrier (D : CoreData M) : Set M := {a | ¬ (D.newTop ∧ a=1)}

variable (D : CoreData M)

theorem CoreData.zero_mem : D.zero∈D.carrier := D.zero_core
theorem CoreData.outside_eq_one (a : M) (h : a∉D.carrier) : a=1 := by
  classical
  by_contra hn
  exact h (fun H=>hn H.2)

theorem CoreData.right_mem {a : M} (ha : a∈D.carrier) (t : M) :
    a*t∈D.carrier := by
  rintro ⟨hl,he⟩
  exact D.no_top hl a t (fun h=>ha ⟨hl,h⟩) he

theorem CoreData.left_mem {a : M} (ha : a∈D.carrier) (t : M) :
    t*a∈D.carrier := by
  classical
  by_cases ht : t∈D.carrier
  · exact D.right_mem ht a
  · rwa [D.outside_eq_one t ht,one_mul]

/-- Literal right and left ideals of the original semigroup; use S^1
as the multiplier set, which is equivalent since its only possible
additional element is the identity. -/
def RightIdeal (J : Set M) : Prop :=
  J⊆D.carrier ∧ ∀ a∈J,∀ t : M,a*t∈J

def LeftIdeal (J : Set M) : Prop :=
  J⊆D.carrier ∧ ∀ a∈J,∀ t : M,t*a∈J

def Nonzero (J : Set M) : Prop := ∃ a∈J,a≠D.zero

theorem rightIdeal_core_test (J : Set M) :
    RightIdeal D J ↔ J⊆D.carrier ∧ ∀ a∈J,∀ t∈D.carrier,a*t∈J := by
  constructor
  · intro h
    exact ⟨h.1,fun a ha t _=>h.2 a ha t⟩
  · rintro ⟨hc,hm⟩
    refine ⟨hc,?_⟩
    intro a ha t
    classical
    by_cases ht : t∈D.carrier
    · exact hm a ha t ht
    · rwa [D.outside_eq_one t ht,mul_one]

theorem leftIdeal_core_test (J : Set M) :
    LeftIdeal D J ↔ J⊆D.carrier ∧ ∀ a∈J,∀ t∈D.carrier,t*a∈J := by
  constructor
  · intro h
    exact ⟨h.1,fun a ha t _=>h.2 a ha t⟩
  · rintro ⟨hc,hm⟩
    refine ⟨hc,?_⟩
    intro a ha t
    classical
    by_cases ht : t∈D.carrier
    · exact hm a ha t ht
    · rwa [D.outside_eq_one t ht,one_mul]

/-- Exactly the conventional completely 0-simple ideal conditions:
zero-simple (nonzero square and no proper nonzero two-sided ideal),
with minimal nonzero one-sided ideals. No finiteness of index sets,
groups, or ideals is assumed. -/
structure CompletelyZeroSimple (D : CoreData M) : Prop where
  square_nonzero : ∃ a∈D.carrier,∃ b∈D.carrier,a*b≠D.zero
  simple : ∀ J : Set M,RightIdeal D J → LeftIdeal D J → Nonzero D J → J=D.carrier
  minRight : ∃ R : Set M,RightIdeal D R ∧ Nonzero D R ∧
    ∀ J : Set M,RightIdeal D J → J⊆R → Nonzero D J → J=R
  minLeft : ∃ L : Set M,LeftIdeal D L ∧ Nonzero D L ∧
    ∀ J : Set M,LeftIdeal D J → J⊆L → Nonzero D J → J=L

variable {D} (H : CompletelyZeroSimple D)
include H

theorem generated_ideal (a : M) (ha : a∈D.carrier) (hn : a≠D.zero) :
    ∀ b∈D.carrier,∃ x y : M,(x*a)*y=b := by
  let J : Set M := {b | ∃ x y : M,(x*a)*y=b}
  have hjc : J⊆D.carrier := by
    rintro z ⟨x,y,rfl⟩
    exact D.right_mem (D.left_mem ha x) y
  have hjr : RightIdeal D J := by
    refine ⟨hjc,?_⟩
    rintro z ⟨x,y,rfl⟩ t
    exact ⟨x,y*t,by simp [mul_assoc]⟩
  have hjl : LeftIdeal D J := by
    refine ⟨hjc,?_⟩
    rintro z ⟨x,y,rfl⟩ t
    exact ⟨t*x,y,by simp [mul_assoc]⟩
  have hjn : Nonzero D J := ⟨a,⟨1,1,by simp⟩,hn⟩
  have he := H.simple J hjr hjl hjn
  intro b hb
  have hb' : b∈J := he.symm ▸ hb
  exact hb'

theorem return_right (a t : M) (ha : a∈D.carrier) (hat : a*t≠D.zero) :
    ∃ c : M,(a*t)*c=a := by
  obtain ⟨R,hR,⟨r,hr,hr0⟩,hmin⟩ := H.minRight
  obtain ⟨x,y,hxy⟩ := generated_ideal H r (hR.1 hr) hr0 a ha
  have hnon : (r*y)*t≠D.zero := by
    intro hn
    apply hat
    calc
      a*t = x*((r*y)*t) := by rw [← hxy]; simp [mul_assoc]
      _ = D.zero := by rw [hn,D.mul_zero]
  let J : Set M := {z | ∃ c : M,((r*y)*t)*c=z}
  have hjR : J⊆R := by
    rintro z ⟨c,rfl⟩
    exact hR.2 _ (hR.2 _ (hR.2 _ hr y) t) c
  have hj : RightIdeal D J := by
    refine ⟨hjR.trans hR.1,?_⟩
    rintro z ⟨c,rfl⟩ m
    exact ⟨c*m,by simp [mul_assoc]⟩
  have hjn : Nonzero D J := ⟨(r*y)*t,⟨1,by simp⟩,hnon⟩
  have he := hmin J hj hjR hjn
  obtain ⟨c,hc⟩ : r∈J := he.symm ▸ hr
  refine ⟨c*y,?_⟩
  calc
    (a*t)*(c*y) = (x*(((r*y)*t)*c))*y := by rw [← hxy]; simp [mul_assoc]
    _ = a := by rw [hc,hxy]

theorem return_left (a t : M) (ha : a∈D.carrier) (hat : t*a≠D.zero) :
    ∃ c : M,c*(t*a)=a := by
  obtain ⟨L,hL,⟨r,hr,hr0⟩,hmin⟩ := H.minLeft
  obtain ⟨x,y,hxy⟩ := generated_ideal H r (hL.1 hr) hr0 a ha
  have hnon : t*(x*r)≠D.zero := by
    intro hn
    apply hat
    calc
      t*a = (t*(x*r))*y := by rw [← hxy]; simp [mul_assoc]
      _ = D.zero := by rw [hn,D.zero_mul]
  let J : Set M := {z | ∃ c : M,c*(t*(x*r))=z}
  have hjL : J⊆L := by
    rintro z ⟨c,rfl⟩
    exact hL.2 _ (hL.2 _ (hL.2 _ hr x) t) c
  have hj : LeftIdeal D J := by
    refine ⟨hjL.trans hL.1,?_⟩
    rintro z ⟨c,rfl⟩ m
    exact ⟨m*c,by rw [mul_assoc]⟩
  have hjn : Nonzero D J := ⟨t*(x*r),⟨1,by simp⟩,hnon⟩
  have he := hmin J hj hjL hjn
  obtain ⟨c,hc⟩ : r∈J := he.symm ▸ hr
  refine ⟨x*c,?_⟩
  calc
    (x*c)*(t*a) = (x*(c*(t*(x*r))))*y := by rw [← hxy]; simp [mul_assoc]
    _ = a := by rw [hc,hxy]

theorem square_eq_core :
    {z : M | ∃ a∈D.carrier,∃ b∈D.carrier,a*b=z}=D.carrier := by
  let J : Set M := {z | ∃ a∈D.carrier,∃ b∈D.carrier,a*b=z}
  have hjc : J⊆D.carrier := by
    rintro z ⟨a,ha,b,hb,rfl⟩; exact D.right_mem ha b
  have hjr : RightIdeal D J := by
    refine ⟨hjc,?_⟩
    rintro z ⟨a,ha,b,hb,rfl⟩ t
    exact ⟨a,ha,b*t,D.right_mem hb t,by rw [mul_assoc]⟩
  have hjl : LeftIdeal D J := by
    refine ⟨hjc,?_⟩
    rintro z ⟨a,ha,b,hb,rfl⟩ t
    exact ⟨t*a,D.left_mem ha t,b,hb,by rw [mul_assoc]⟩
  obtain ⟨a,ha,b,hb,h0⟩ := H.square_nonzero
  exact H.simple J hjr hjl ⟨a*b,⟨a,ha,b,hb,rfl⟩,h0⟩

/-- For every nonzero a, a S a is nonzero. Use S²=S; a nonzero
triple of core elements can be expressed using three copies of a,
so the intervening multiplier is actually in S, not merely S^1. -/
theorem sandwich_nonzero (a : M) (ha : a∈D.carrier) (ha0 : a≠D.zero) :
    ∃ t∈D.carrier,(a*t)*a≠D.zero := by
  classical
  by_contra hneg
  have hkill : ∀ t∈D.carrier,(a*t)*a=D.zero := by
    intro t ht
    by_contra h0
    exact hneg ⟨t,ht,h0⟩
  obtain ⟨b,hb,c,hc,hbc⟩ := H.square_nonzero
  have hb' : b∈({z : M | ∃ x∈D.carrier,∃ y∈D.carrier,x*y=z} : Set M) :=
    (square_eq_core H).symm ▸ hb
  obtain ⟨d,hd,e,he,hde⟩ := hb'
  have hdn : d≠D.zero := by intro hh; rw [←hde,hh,D.zero_mul,D.zero_mul] at hbc; exact hbc rfl
  have hen : e≠D.zero := by intro hh; rw [←hde,hh,D.mul_zero,D.zero_mul] at hbc; exact hbc rfl
  have hcn : c≠D.zero := by intro hh; rw [hh,D.mul_zero] at hbc; exact hbc rfl
  obtain ⟨x,y,hx⟩ := generated_ideal H a ha ha0 d hd
  obtain ⟨z,w,hz⟩ := generated_ideal H a ha ha0 e he
  obtain ⟨v,q,hv⟩ := generated_ideal H a ha ha0 c hc
  let t := (((y*z)*a)*w)*v
  have ht : t∈D.carrier := D.right_mem (D.right_mem (D.left_mem ha (y*z)) w) v
  have H0 := hkill t ht
  apply hbc
  calc
    b*c = (d*e)*c := by rw [hde]
    _ = (x*((a*t)*a))*q := by rw [←hx,←hz,←hv]; simp [t,mul_assoc]
    _ = D.zero := by rw [H0,D.mul_zero,D.zero_mul]

theorem intrinsic_regular (a : M) : ∃ b : M,a*b*a=a := by
  classical
  by_cases hcore : a∈D.carrier
  · by_cases hzero : a=D.zero
    · exact ⟨1,by rw [hzero,D.zero_mul,D.zero_mul]⟩
    · obtain ⟨t,ht,hnt⟩ := sandwich_nonzero H a hcore hzero
      obtain ⟨u,hu⟩ := return_right H a (t*a) hcore (by simpa [mul_assoc] using hnt)
      obtain ⟨v,hv⟩ := return_left H a (a*t) hcore hnt
      have hu' : ((a*t)*a)*u=a := by simpa [mul_assoc] using hu
      refine ⟨t*v,?_⟩
      calc
        (a*(t*v))*a = (a*(t*v))*(((a*t)*a)*u) := by rw [hu']
        _ = (a*t)*(v*((a*t)*a))*u := by simp [mul_assoc]
        _ = a := by rw [hv,hu']
  · have H0 := D.outside_eq_one a hcore
    exact ⟨1,by simp [H0]⟩

def intrinsicBiRow : BiRow M where
  zero := D.zero
  zero_mul := D.zero_mul
  mul_zero := D.mul_zero
  newTop := D.newTop
  no_top := D.no_top
  regular := intrinsic_regular H
  reverseR := return_right H
  reverseL := return_left H

end Miller
