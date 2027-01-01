import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic

open BigOperators
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- All four coordinates of a finite joint probability law. Values are indexed
    by finite types; the probabilities are arbitrary real numbers. -/
abbrev Table (O A B Z : Type) := O → A → B → Z → ℝ

variable {O A B Z : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype Z]

def total (p : Table O A B Z) : ℝ := ∑ o, ∑ a, ∑ b, ∑ z, p o a b z
def margO (p : Table O A B Z) (o : O) : ℝ := ∑ a, ∑ b, ∑ z, p o a b z
def margA (p : Table O A B Z) (a : A) : ℝ := ∑ o, ∑ b, ∑ z, p o a b z
def margB (p : Table O A B Z) (b : B) : ℝ := ∑ o, ∑ a, ∑ z, p o a b z
def margZ (p : Table O A B Z) (z : Z) : ℝ := ∑ o, ∑ a, ∑ b, p o a b z
def oa (p : Table O A B Z) (o : O) (a : A) : ℝ := ∑ b, ∑ z, p o a b z
def ob (p : Table O A B Z) (o : O) (b : B) : ℝ := ∑ a, ∑ z, p o a b z
def az (p : Table O A B Z) (a : A) (z : Z) : ℝ := ∑ o, ∑ b, p o a b z
def bz (p : Table O A B Z) (b : B) (z : Z) : ℝ := ∑ o, ∑ a, p o a b z
def oaz (p : Table O A B Z) (o : O) (a : A) (z : Z) : ℝ := ∑ b, p o a b z
def obz (p : Table O A B Z) (o : O) (b : B) (z : Z) : ℝ := ∑ a, p o a b z

def Nonnegative (p : Table O A B Z) : Prop := ∀ o a b z, 0 ≤ p o a b z

/-- Atom-by-atom conditional independence of origin and endpoint, given A. -/
def MarkovA (p : Table O A B Z) : Prop :=
  ∀ o a z, oaz p o a z * margA p a = oa p o a * az p a z

/-- Analogous condition on the other arm. -/
def MarkovB (p : Table O A B Z) : Prop :=
  ∀ o b z, obz p o b z * margB p b = ob p o b * bz p b z

def Increasing (p : Table O A B Z) (vo : O → ℝ) (va : A → ℝ)
    (vb : B → ℝ) (vz : Z → ℝ) : Prop :=
  ∀ o a b z, 0 < p o a b z →
    vo o ≤ va a ∧ vo o ≤ vb b ∧ va a ≤ vz z ∧ vb b ≤ vz z

/-- Finite-support conditional mean equations, on every nonempty possible
    history. At the middle times the history contains the origin and middle
    coordinate, so this is the full natural-filtration martingale property
    on a diamond. The O→Z equation follows from O→A and A→Z; we prove it below. -/
def Martingale (p : Table O A B Z) (vo : O → ℝ) (va : A → ℝ)
    (vb : B → ℝ) (vz : Z → ℝ) : Prop :=
  (∀ o, ∑ a, (va a - vo o) * oa p o a = 0) ∧
  (∀ o, ∑ b, (vb b - vo o) * ob p o b = 0) ∧
  (∀ o a, ∑ z, (vz z - va a) * oaz p o a z = 0) ∧
  (∀ o b, ∑ z, (vz z - vb b) * obz p o b z = 0)

def so (i : Fin 2) : ℝ := if i = 0 then 0 else 1
def sa (_ : Fin 1) : ℝ := 3/2
def sb (i : Fin 2) : ℝ := if i = 0 then 0 else 3
def sz (i : Fin 2) : ℝ := if i = 0 then 2 else 3

abbrev STable := Table (Fin 2) (Fin 1) (Fin 2) (Fin 2)
def SRealizes (p : STable) : Prop :=
  Nonnegative p ∧ (∀ i, margO p i = 1/2) ∧
  margA p 0 = 1 ∧ (∀ i, margB p i = 1/2) ∧ (∀ i, margZ p i = 1/2)

def sWitness : STable := fun o _ b z => if o = b ∧ b = z then 1/2 else 0

theorem s_witness_realizes : SRealizes sWitness := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o a b z
    unfold sWitness
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [margO, sWitness, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  · norm_num [margA, sWitness, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  · intro i
    fin_cases i <;> norm_num [margB, sWitness, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  · intro i
    fin_cases i <;> norm_num [margZ, sWitness, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]

theorem s_witness_increasing : Increasing sWitness so sa sb sz := by
  intro o a b z h
  fin_cases o <;> fin_cases a <;> fin_cases b <;> fin_cases z <;>
    norm_num [sWitness, so, sa, sb, sz] at *

theorem s_no_increasing_markov (p : STable) (hr : SRealizes p)
    (hi : Increasing p so sa sb sz) (hm : MarkovA p) : False := by
  rcases hr with ⟨hn, ho, ha, hb, hz⟩
  have zero1 (z : Fin 2) : p 1 0 0 z = 0 := by
    have q := hn 1 0 0 z
    by_contra h
    have t := (hi 1 0 0 z (lt_of_le_of_ne q (Ne.symm h))).2.1
    norm_num [so, sb] at t
  have zero2 (o : Fin 2) : p o 0 1 0 = 0 := by
    have q := hn o 0 1 0
    by_contra h
    have t := (hi o 0 1 0 (lt_of_le_of_ne q (Ne.symm h))).2.2.2
    norm_num [sb, sz] at t
  have hO0 := ho 0
  have hO1 := ho 1
  have hB0 := hb 0
  have hB1 := hb 1
  have hZ0 := hz 0
  have hZ1 := hz 1
  have z10 := zero1 0
  have z11 := zero1 1
  have z00 := zero2 0
  have zz1 := zero2 1
  have n0001 := hn 0 0 0 1
  have n0011 := hn 0 0 1 1
  simp [margO, margB, margZ, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at hO0 hO1 hB0 hB1 hZ0 hZ1
  have t0 : p 0 0 1 1 = 0 := by linarith
  have t1 : p 0 0 0 1 = 0 := by linarith
  have t2 : p 0 0 0 0 = 1/2 := by linarith
  have m := hm 0 0 0
  have e1 : oa p 0 0 = 1/2 := by
    simp [oa, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at *
    linarith
  have e2 : az p 0 0 = 1/2 := by
    simp [az, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at *
    linarith
  have e3 : oaz p 0 0 0 = 1/2 := by
    simp [oaz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
    linarith
  rw [ha, e1, e2, e3] at m
  norm_num at m

/-- The state values and atom probabilities in order −1,0,1 or −1,0,4
    (the terminal support is −1,1,4). -/
def mo (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 0 else 1
def ma (i : Fin 2) : ℝ := if i = 0 then -1 else 1
def mb (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 0 else 4
def mz (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 1 else 4
def po (i : Fin 3) : ℝ := if i = 1 then 1/2 else 1/4
def pa (_ : Fin 2) : ℝ := 1/2
def pb (i : Fin 3) : ℝ := if i = 0 then 2/5 else if i = 1 then 1/2 else 1/10
def pz (i : Fin 3) : ℝ := if i = 0 then 13/20 else if i = 1 then 1/4 else 1/10

abbrev MTable := Table (Fin 3) (Fin 2) (Fin 3) (Fin 3)
def MRealizes (p : MTable) : Prop :=
  Nonnegative p ∧ (∀ i, margO p i = po i) ∧ (∀ i, margA p i = pa i) ∧
  (∀ i, margB p i = pb i) ∧ (∀ i, margZ p i = pz i)

def mWitness : MTable := fun o a b z =>
  if o = 1 ∧ a = 0 ∧ b = 1 ∧ z = 0 then 1/4 else
  if o = 1 ∧ a = 1 ∧ b = 1 ∧ z = 1 then 1/4 else
  if o = 0 ∧ a = 0 ∧ b = 0 ∧ z = 0 then 1/4 else
  if o = 2 ∧ a = 1 ∧ b = 0 ∧ z = 0 then 3/20 else
  if o = 2 ∧ a = 1 ∧ b = 2 ∧ z = 2 then 1/10 else 0

theorem m_witness_realizes : MRealizes mWitness := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o a b z
    unfold mWitness
    split <;> try norm_num
    split <;> try norm_num
    split <;> try norm_num
    split <;> try norm_num
    split <;> norm_num
  · intro i
    fin_cases i <;> norm_num [margO, mWitness, po, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro i
    fin_cases i <;> norm_num [margA, mWitness, pa, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro i
    fin_cases i <;> norm_num [margB, mWitness, pb, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro i
    fin_cases i <;> norm_num [margZ, mWitness, pz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num

theorem m_witness_martingale : Martingale mWitness mo ma mb mz := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o
    fin_cases o <;> norm_num [oa, mWitness, mo, ma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro o
    fin_cases o <;> norm_num [ob, mWitness, mo, mb, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro o a
    fin_cases o <;> fin_cases a <;>
      norm_num [oaz, mWitness, ma, mz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num
  · intro o b
    fin_cases o <;> fin_cases b <;>
      norm_num [obz, mWitness, mb, mz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> simp (disch := decide) <;> norm_num


theorem oa_nonneg {p : Table O A B Z} (hn : Nonnegative p) (o : O) (a : A) :
    0 ≤ oa p o a := by
  unfold oa
  exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => hn o a b z

theorem ob_nonneg {p : Table O A B Z} (hn : Nonnegative p) (o : O) (b : B) :
    0 ≤ ob p o b := by
  unfold ob
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => hn o a b z

theorem oaz_nonneg {p : Table O A B Z} (hn : Nonnegative p) (o : O) (a : A) (z : Z) :
    0 ≤ oaz p o a z := by
  unfold oaz
  exact Finset.sum_nonneg fun b _ => hn o a b z

theorem obz_nonneg {p : Table O A B Z} (hn : Nonnegative p) (o : O) (b : B) (z : Z) :
    0 ≤ obz p o b z := by
  unfold obz
  exact Finset.sum_nonneg fun a _ => hn o a b z

theorem oa_sum_oaz (p : Table O A B Z) (o : O) (a : A) :
    oa p o a = ∑ z, oaz p o a z := by
  unfold oa oaz
  exact Finset.sum_comm

theorem ob_sum_obz (p : Table O A B Z) (o : O) (b : B) :
    ob p o b = ∑ z, obz p o b z := by
  unfold ob obz
  exact Finset.sum_comm

theorem margO_sum_oa (p : Table O A B Z) (o : O) :
    margO p o = ∑ a, oa p o a := rfl
theorem margO_sum_ob (p : Table O A B Z) (o : O) :
    margO p o = ∑ b, ob p o b := by
  unfold margO ob
  exact Finset.sum_comm
theorem margA_sum_oa (p : Table O A B Z) (a : A) :
    margA p a = ∑ o, oa p o a := rfl
theorem margB_sum_ob (p : Table O A B Z) (b : B) :
    margB p b = ∑ o, ob p o b := rfl
theorem margZ_sum_az (p : Table O A B Z) (z : Z) :
    margZ p z = ∑ a, az p a z := by
  unfold margZ az
  exact Finset.sum_comm
theorem az_sum_oaz (p : Table O A B Z) (a : A) (z : Z) :
    az p a z = ∑ o, oaz p o a z := rfl
theorem margZ_sum_obz (p : Table O A B Z) (z : Z) :
    margZ p z = ∑ o, ∑ b, obz p o b z := by
  unfold margZ obz
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_comm
theorem sum_oaz_eq_sum_obz (p : Table O A B Z) (o : O) (z : Z) :
    (∑ a, oaz p o a z) = ∑ b, obz p o b z := by
  unfold oaz obz
  exact Finset.sum_comm

/-- A direct finite conditional-moment proof of the second counterexample.
    The terminal tilt in the paper is not needed for this equivalent proof. -/
theorem m_no_markov_martingale (p : MTable) (hr : MRealizes p)
    (hM : Martingale p mo ma mb mz) (hK : MarkovA p) : False := by
  rcases hr with ⟨hn, ho, ha, hb, hz⟩
  rcases hM with ⟨hOA, hOB, hAZ, hBZ⟩
  have eOA : oa p 2 0 = 0 := by
    have h := hOA 2
    simp (disch := decide) [mo, ma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at h
    norm_num at h
    linarith
  have eoaz : oaz p 2 0 2 = 0 := by
    rw [oa_sum_oaz] at eOA
    simp [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at eOA
    have n0 := oaz_nonneg hn 2 0 0
    have n1 := oaz_nonneg hn 2 0 1
    have n2 := oaz_nonneg hn 2 0 2
    linarith
  have eAZ (o : Fin 3) : oaz p o 0 2 = 0 := by
    have h := hAZ o 0
    simp (disch := decide) [ma, mz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at h
    norm_num at h
    have n1 := oaz_nonneg hn o 0 1
    have n2 := oaz_nonneg hn o 0 2
    linarith
  have eAZ0 : az p 0 2 = 0 := by
    rw [az_sum_oaz]
    exact Finset.sum_eq_zero fun o _ => eAZ o
  have eMO : oa p 2 1 = 1/4 := by
    have h := ho 2
    rw [margO_sum_oa] at h
    simp (disch := decide) [po, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at h
    norm_num at h
    linarith
  have eMZ : az p 1 2 = 1/10 := by
    have h := hz 2
    rw [margZ_sum_az] at h
    simp (disch := decide) [pz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at h
    norm_num at h
    linarith
  have eMA : margA p 1 = 1/2 := ha 1
  have eMarkov := hK 2 1 2
  rw [eMO, eMZ, eMA] at eMarkov
  have eJoint : oaz p 2 1 2 = 1/20 := by linarith
  have eBZ (o : Fin 3) : obz p o 2 0 = 0 ∧ obz p o 2 1 = 0 := by
    have h := hBZ o 2
    simp (disch := decide) [mb, mz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at h
    norm_num at h
    have n0 := obz_nonneg hn o 2 0
    have n1 := obz_nonneg hn o 2 1
    constructor <;> linarith
  have eOB (o : Fin 3) : ob p o 2 = obz p o 2 2 := by
    rw [ob_sum_obz]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, (eBZ o).1, (eBZ o).2]
  have eSumB := hb 2
  rw [margB_sum_ob] at eSumB
  simp (disch := decide) [eOB, pb, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at eSumB
  norm_num at eSumB
  have eSumZ := hz 2
  rw [margZ_sum_obz] at eSumZ
  simp (disch := decide) [pz, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] at eSumZ
  norm_num at eSumZ
  have n00 := obz_nonneg hn 0 0 2
  have n01 := obz_nonneg hn 0 1 2
  have n10 := obz_nonneg hn 1 0 2
  have n11 := obz_nonneg hn 1 1 2
  have n20 := obz_nonneg hn 2 0 2
  have n21 := obz_nonneg hn 2 1 2
  have z20 : obz p 2 0 2 = 0 := by linarith
  have z21 : obz p 2 1 2 = 0 := by linarith
  have joint_eq := sum_oaz_eq_sum_obz p 2 2
  simp [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, eoaz, eJoint, z20, z21] at joint_eq
  have eOb2 : ob p 2 2 = 1/20 := by
    rw [eOB]
    linarith
  have h := hOB 2
  simp (disch := decide) [mo, mb, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, eOb2] at h
  norm_num at h
  have n0 := ob_nonneg hn 2 0
  have n1 := ob_nonneg hn 2 1
  have hO := ho 2
  rw [margO_sum_ob] at hO
  simp (disch := decide) [po, Fin.sum_univ_three, eOb2] at hO
  norm_num at hO
  linarith

/-- Both exact finite-coordinate counterexamples, stated in a way that
    quantifies over all (real-valued) probability mass tables. -/
theorem stochastic_diamond :
    (∃ p : STable, SRealizes p ∧ Increasing p so sa sb sz) ∧
    ¬ (∃ p : STable, SRealizes p ∧ Increasing p so sa sb sz ∧ MarkovA p ∧ MarkovB p) :=
  ⟨⟨sWitness, s_witness_realizes, s_witness_increasing⟩,
   fun ⟨p, hr, hi, hma, _⟩ => s_no_increasing_markov p hr hi hma⟩

theorem martingale_diamond :
    (∃ p : MTable, MRealizes p ∧ Martingale p mo ma mb mz) ∧
    ¬ (∃ p : MTable, MRealizes p ∧ Martingale p mo ma mb mz ∧ MarkovA p ∧ MarkovB p) :=
  ⟨⟨mWitness, m_witness_realizes, m_witness_martingale⟩,
   fun ⟨p, hr, hM, hma, _⟩ => m_no_markov_martingale p hr hM hma⟩

#print axioms stochastic_diamond
#print axioms martingale_diamond
end
end JuilletDiamond

