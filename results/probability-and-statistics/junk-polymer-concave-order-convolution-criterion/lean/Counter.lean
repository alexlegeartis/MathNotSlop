import Periodic
import Bounded
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

def atomMass (a b : ℝ) (i : ℤ) : ℝ :=
  if i=0 then b else if i=(-1) ∨ i=1 then a else 0

def threeLaw (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (h : 2*a+b=1) : Law ℤ where
  mass := atomMass a b
  nonneg i := by unfold atomMass; split <;> (try split) <;> simp [ha,hb]
  summable := by
    apply summable_of_ne_finset_zero (s:={-1,0,1})
    intro i hi
    have H : i≠(-1) ∧ i≠0 ∧ i≠1 := by simpa using hi
    simp [atomMass,H.1,H.2.1,H.2.2]
  total := by
    rw [tsum_eq_sum (s:={-1,0,1})]
    · norm_num [atomMass]; linarith
    · intro i hi
      have H : i≠(-1) ∧ i≠0 ∧ i≠1 := by simpa using hi
      simp [atomMass,H.1,H.2.1,H.2.2]

def p0 : Law ℤ := threeLaw (3/10) (2/5) (by norm_num) (by norm_num) (by norm_num)
def q0 : Law ℤ := threeLaw (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)

theorem threeLaw_support (a b : ℝ) (ha hb h) : Supported 1 (threeLaw a b ha hb h) := by
  intro i hi
  change atomMass a b i=0
  have H0 : i≠0 := by intro e; subst i; norm_num at hi
  have H1 : i≠1 := by intro e; subst i; norm_num at hi
  have H2 : i≠(-1) := by intro e; subst i; norm_num at hi
  simp [atomMass,H0,H1,H2]

def SymUnimodal (p : Law ℤ) : Prop :=
  (∀ i, p (-i) = p i) ∧ (∀ i j : ℤ, 0 ≤ i → i ≤ j → p j ≤ p i)

theorem three_sym_unimodal (a b : ℝ) (ha hb h) (hle : a≤b) :
    SymUnimodal (threeLaw a b ha hb h) := by
  constructor
  · intro i
    change atomMass a b (-i)=atomMass a b i
    by_cases h0 : i=0
    · simp [h0]
    by_cases h1 : i=1
    · simp [h1,atomMass]
    by_cases hn : i=(-1)
    · simp [hn,atomMass]
    have hn0 : -i≠0 := by omega
    have hn1 : -i≠1 := by omega
    have hnn : -i≠(-1) := by omega
    simp [atomMass,h0,h1,hn,hn0,hn1,hnn]
  · intro i j hi hij
    change atomMass a b j≤atomMass a b i
    have hj : 0≤j := hi.trans hij
    by_cases h0 : i=0
    · subst i; unfold atomMass; simp only [if_pos rfl]
      split
      · exact le_rfl
      · split
        · exact hle
        · exact hb
    by_cases h1 : i=1
    · subst i
      have hj0 : j≠0 := by omega
      have hjn : j≠(-1) := by omega
      simp [atomMass,hj0,hjn]
      split <;> simp [ha]
    · have h2 : i≠(-1) := by omega
      have hj0 : j≠0 := by omega
      have hj1 : j≠1 := by omega
      have hjn : j≠(-1) := by omega
      simp [atomMass,h0,h1,h2,hj0,hj1,hjn]

/-- Exact Eq.(5.1) witness: sorted bijective enumeration of the whole
    interval of 2K+1 sites, all leading sums (including empty/full). -/
def MajorizedK (K : ℕ) (p q : Law ℤ) : Prop :=
  ∃ σ τ : Fin (2*K+1)→ℤ,
    Injective σ ∧ Injective τ ∧
    range σ=Set.Icc (-(K:ℤ)) (K:ℤ) ∧ range τ=Set.Icc (-(K:ℤ)) (K:ℤ) ∧
    Antitone (p ∘ σ) ∧ Antitone (q ∘ τ) ∧
    ∀ m≤2*K+1, (∑ i∈univ.filter (fun i : Fin (2*K+1) => i.val<m),p (σ i)) ≤
      ∑ i∈univ.filter (fun i : Fin (2*K+1) => i.val<m),q (τ i)

def order3 : Fin 3→ℤ := fun i => if i.val=0 then 0 else if i.val=1 then -1 else 1

theorem order3_inj : Injective order3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [order3] at *

theorem order3_range : range order3=Set.Icc (-1:ℤ) 1 := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> norm_num [order3,Set.mem_Icc]
  · intro hi
    rw [Set.mem_Icc] at hi
    obtain hi | hi | hi : i = -1 ∨ i=0 ∨ i=1 := by omega
    · subst i; exact ⟨1,by norm_num [order3]⟩
    · subst i; exact ⟨0,by norm_num [order3]⟩
    · subst i; exact ⟨2,by norm_num [order3]⟩

theorem majorized_example : MajorizedK 1 p0 q0 := by
  refine ⟨order3,order3,order3_inj,order3_inj,by simpa using order3_range,by simpa using order3_range,?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Function.comp_def,order3,p0,threeLaw,atomMass] at *
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Function.comp_def,order3,q0,threeLaw,atomMass] at *
  · intro m hm
    have H : m≤3 := by omega
    interval_cases m <;> simp [Finset.sum_filter,Fin.sum_univ_succ,order3,p0,q0,threeLaw,atomMass] <;> norm_num

def altRow (c : ℝ) (j : ZMod 2) : ℝ := if j=0 then 1+c else 1-c

theorem altRow_pos {c : ℝ} (hc : 0<c) (h1 : c<1) (j : ZMod 2) : 0<altRow c j := by
  unfold altRow; split <;> linarith

theorem three_partition_real (a b c : ℝ) (ha hb h) (u : ZMod 2) :
    part (residue 2 (threeLaw a b ha hb h)) (altRow c) u =
      if u=0 then 1+c*(b-2*a) else 1-c*(b-2*a) := by
  have H := push_weighted (fun i : ℤ => (i:ZMod 2)) (threeLaw a b ha hb h)
    (fun j => altRow c (j+u))
  change (∑' i : ℤ, atomMass a b i*altRow c ((i:ZMod 2)+u)) =
    part (residue 2 (threeLaw a b ha hb h)) (altRow c) u at H
  rw [← H,tsum_eq_sum (s:={-1,0,1})]
  · have hc : u=0 ∨ u=1 := by
      have hv : u.val<2 := ZMod.val_lt u
      obtain he | he : u.val=0 ∨ u.val=1 := by omega
      · left; apply ZMod.val_injective; simpa using he
      · right; apply ZMod.val_injective; exact he.trans ((by decide : (1:ZMod 2).val=1).symm)
    have hb' : b=1-2*a := by linarith
    have he : (-1:ZMod 2)=1 := by decide
    have he' : (1:ZMod 2)+1=0 := by decide
    have he2 : (2:ZMod 2)=0 := by decide
    obtain rfl|rfl := hc <;> norm_num [atomMass,altRow,he,he',hb'] <;> (try simp [he2]) <;> ring
  · intro i hi
    have H : i≠(-1) ∧ i≠0 ∧ i≠1 := by simpa using hi
    simp [atomMass,H.1,H.2.1,H.2.2]

theorem p0_partition_real (c : ℝ) (u : ZMod 2) :
    part (residue 2 p0) (altRow c) u = if u=0 then 1-c/5 else 1+c/5 := by
  rw [p0,three_partition_real]
  split <;> ring

theorem q0_partition_real (c : ℝ) (u : ZMod 2) :
    part (residue 2 q0) (altRow c) u = 1 := by
  rw [q0,three_partition_real]
  split <;> ring

theorem actual_periodic_values (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) (u : ZMod 2) :
    (partition p0 (periodicRow n (altRow c) u)).toReal = (if u=0 then 1-c/5 else 1+c/5) ∧
    (partition q0 (periodicRow n (altRow c) u)).toReal=1 := by
  rw [periodic_partition n p0 _ (altRow_pos hc h1),periodic_partition n q0 _ (altRow_pos hc h1),
    ENNReal.toReal_ofReal (periodic_part_nonneg p0 _ (altRow_pos hc h1) _),
    ENNReal.toReal_ofReal (periodic_part_nonneg q0 _ (altRow_pos hc h1) _),
    p0_partition_real,q0_partition_real]
  exact ⟨rfl,rfl⟩

theorem refutation_periodic (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    ¬Universal (n+1) p0 q0 := by
  intro h
  have H := universal_implies_periodic (N:=2) n p0 q0 h (altRow c) (altRow_pos hc h1) 1
  simp only [q0_partition_real,sl,sub_self,max_self,sum_const_zero] at H
  have Hp : sl 1 (part (residue 2 p0) (altRow c) 1)>0 := by
    rw [p0_partition_real,if_neg (by decide : (1:ZMod 2)≠0)]
    exact lt_of_lt_of_le (by linarith : 0<(1+c/5)-1) (le_max_left _ _)
  have H' := single_le_sum (f:=fun u : ZMod 2 => sl 1 (part (residue 2 p0) (altRow c) u))
    (fun _ _ => le_max_right _ _) (mem_univ 1)
  simp only [sl] at Hp H'
  linarith

theorem pinned_refutation (n : ℕ) :
    ∃ p q : Law ℤ, Supported 1 p ∧ Supported 1 q ∧ SymUnimodal p ∧ SymUnimodal q ∧
      MajorizedK 1 p q ∧ ¬Universal (n+1) p q :=
  ⟨p0,q0,threeLaw_support _ _ _ _ _,threeLaw_support _ _ _ _ _,
    three_sym_unimodal _ _ _ _ _ (by norm_num),three_sym_unimodal _ _ _ _ _ (by norm_num),
    majorized_example,refutation_periodic n (c:=1/2) (by norm_num) (by norm_num)⟩

end
end Junk

