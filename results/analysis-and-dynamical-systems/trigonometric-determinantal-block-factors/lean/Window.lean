module
public import Grouping
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set
namespace TDBF
variable {A : Type*} [MeasurableSpace A]

def site {n t : ℕ} (q : Sigma (fun _ : Fin n=>Fin t)) : ℤ :=
  (q.1.val*t+q.2.val : ℕ)
theorem site_injective {n t : ℕ} (ht : 0<t) :
    Function.Injective (site (n:=n) (t:=t)) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have he : i.val*t+r.val=j.val*t+s.val := by
    change ((i.val*t+r.val:ℕ):ℤ)=((j.val*t+s.val:ℕ):ℤ) at h
    exact_mod_cast h
  have hi : i.val=j.val := by
    rcases lt_trichotomy i.val j.val with hl|heq|hg
    · have h1 := Nat.mul_le_mul_right t (show i.val+1≤j.val by omega)
      rw [Nat.add_mul,one_mul] at h1
      have hr := r.isLt
      omega
    · exact heq
    · have hji : j.val + 1 ≤ i.val := by omega
      have h1 := Nat.mul_le_mul_right t hji
      rw [Nat.add_mul,one_mul] at h1
      have hs := s.isLt
      omega
  have hii : i=j := Fin.ext hi
  subst j
  have hss : r=s := Fin.ext (by omega)
  subst s
  rfl

theorem site_cover {n t : ℕ} (ht : 0<t) (q : Fin (t*n)) :
    ∃ (i : Fin n) (r : Fin t), q.val=i.val*t+r.val := by
  have hi : q.val/t<n := (Nat.div_lt_iff_lt_mul ht).mpr (by simpa [Nat.mul_comm] using q.isLt)
  exact ⟨⟨q.val/t,hi⟩,⟨q.val%t,Nat.mod_lt _ ht⟩,by
    change q.val=(q.val/t)*t+q.val%t
    simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div q.val t).symm⟩

def joinWindow {t : ℕ} (r : Fin t) (x y : Fin t→A) : Fin t→A :=
  fun j=>if h:r.val+j.val<t then x ⟨r.val+j.val,h⟩ else
    y ⟨r.val+j.val-t,by have hr:=r.isLt; have hj:=j.isLt; omega⟩

theorem join_measurable {t : ℕ} (r : Fin t) :
    Measurable (fun z : (Fin t→A)×(Fin t→A)=>joinWindow r z.1 z.2) := by
  apply measurable_pi_lambda
  intro j
  unfold joinWindow
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

def EdgeOK {t : ℕ} (g : (Fin t→A)→Bool) (z : (Fin t→A)×(Fin t→A)) : Prop :=
  ∀ r : Fin t,g (joinWindow r z.1 z.2)=true

theorem edge_measurable {t : ℕ} {g : (Fin t→A)→Bool} (hg : Measurable g) :
    MeasurableSet {z | EdgeOK g z} := by
  change MeasurableSet {z : (Fin t→A)×(Fin t→A) | ∀ r : Fin t,g (joinWindow r z.1 z.2)=true}
  rw [show {z : (Fin t→A)×(Fin t→A) | ∀ r : Fin t,g (joinWindow r z.1 z.2)=true} =
      ⋂ r : Fin t, (fun z : (Fin t→A)×(Fin t→A)=>g (joinWindow r z.1 z.2)) ⁻¹' {true} by ext z; simp]
  exact MeasurableSet.iInter fun r=>(hg.comp (join_measurable r)) (measurableSet_singleton true)

noncomputable def edgeWeight {t : ℕ} (g : (Fin t→A)→Bool) (z : (Fin t→A)×(Fin t→A)) : ℝ := by
  classical
  exact if EdgeOK g z then 1 else 0

theorem edgeWeight_measurable {t : ℕ} {g : (Fin t→A)→Bool} (hg : Measurable g) :
    Measurable (edgeWeight g) := by
  classical
  exact measurable_const.ite (edge_measurable hg) measurable_const

theorem edgeWeight_bounds {t : ℕ} (g : (Fin t→A)→Bool) (x y : Fin t→A) :
    0≤edgeWeight g (x,y) ∧ edgeWeight g (x,y)≤1 := by
  classical
  unfold edgeWeight; split <;> norm_num

def inputBlock {t : ℕ} (u : ℤ→A) (i : ℕ) : Fin t→A :=
  fun j=>u (i*t+j.val : ℕ)

theorem join_input {t : ℕ} (u : ℤ→A) (i : ℕ) (r : Fin t) :
    joinWindow r (inputBlock u i) (inputBlock u (i+1)) =
    fun j=>u (i*t+r.val+j.val : ℕ) := by
  funext j
  unfold joinWindow inputBlock
  split
  · apply congrArg u
    simp only [Fin.val_mk]
    exact_mod_cast (show i*t+(r.val+j.val)=i*t+r.val+j.val by omega)
  · apply congrArg u
    simp only [Fin.val_mk]
    exact_mod_cast (show (i+1)*t+(r.val+j.val-t)=i*t+r.val+j.val by rw [Nat.add_mul,one_mul]; omega)

def pathEvent {B : Type*} (W : B×B→ℝ) (n : ℕ) (x : Fin (n+1)→B) : Prop :=
  ∀ i : Fin n, W (x i.castSucc,x i.succ)=1

theorem block_event {t n : ℕ} (ht : 0<t) (u : ℤ→A) (g : (Fin t→A)→Bool) :
    (∀ q : Fin (t*n),g (fun j=>u (q.val+j.val : ℕ))=true) ↔
      pathEvent (edgeWeight g) n (fun i=>inputBlock u i.val) := by
  classical
  unfold pathEvent
  simp only [edgeWeight,Fin.val_castSucc,Fin.val_succ]
  constructor
  · intro h i
    by_cases he : EdgeOK g (inputBlock u i.val,inputBlock u (i.val+1))
    · simp [he]
    · exfalso
      apply he
      intro r
      rw [join_input]
      have hq : i.val*t+r.val<t*n := by
        have h1 := Nat.mul_le_mul_right t (show i.val+1≤n by omega)
        rw [Nat.add_mul,one_mul] at h1
        rw [Nat.mul_comm t n]
        have hr := r.isLt
        omega
      exact h ⟨i.val*t+r.val,hq⟩
  · intro h q
    obtain ⟨i,r,hq⟩ := site_cover ht q
    have hi := h i
    have he : EdgeOK g (inputBlock u i.val,inputBlock u (i.val+1)) := by
      by_contra hn
      simp [hn] at hi
    have hh := he r
    rw [join_input,←hq] at hh
    exact hh

#print axioms TDBF.block_event
end TDBF
