import Reverse
import Events
namespace DK
open MeasureTheory Set
open scoped Classical
def BE (s t : ℕ) (U : Set ℤ) : Set Omega :=
 {ω | (back (env ω) alive s U t).Nonempty}
noncomputable def D (p : Params) (t j : ℕ) := P p (BE 0 t (Icc 0 ((j:ℤ)-1)))
lemma bm (s t : ℕ) (U : Set ℤ) (x : ℤ) :
 MeasurableSet {ω : Omega | x ∈ back (env ω) alive s U t} := by
 induction t generalizing x with
 | zero => by_cases h : x ∈ U <;> simp [back,h]
 | succ t ih =>
   have eq : {ω : Omega | x ∈ back (env ω) alive s U (t+1)} =
       ⋃ b : Bool, {ω : Omega | allow (env ω (s+t) x) b} ∩
          {ω : Omega | go x b ∈ back (env ω) alive s U t} := by
     ext ω; simp [back,pred,alive]
   rw [eq]
   apply MeasurableSet.iUnion
   intro b
   exact ((show Measurable (fun ω : Omega => (ω (s+t) x).1) by fun_prop)
     (show MeasurableSet {a : Env | allow a b} from (Set.to_countable _).measurableSet)).inter (ih _)
lemma BE_meas (s t : ℕ) (U : Set ℤ) : MeasurableSet (BE s t U) := by
  rw [show BE s t U = ⋃ x : ℤ, {ω : Omega | x ∈ back (env ω) alive s U t} by
        ext ω; simp [BE,Set.Nonempty]]
  exact MeasurableSet.iUnion (bm s t U)
lemma BE_dep (s t : ℕ) (U : Set ℤ) :
    depends (Finset.Ico s (s+t)) (fun ω => decide (ω∈BE s t U)) := by
  intro ω ψ h
  have hb := back_congr (env ω) (env ψ) alive alive s t U
    (fun i hi => by unfold env; rw [h (s+i) (by simp <;> omega)]) (fun _ _ => rfl)
  simp only [BE,mem_setOf_eq,hb]
lemma back_shift (ω : Omega) (s t : ℕ) (l : ℤ) (U : Set ℤ) (x : ℤ) :
    x ∈ back (env (fun n k => ω (s+n) (l+k))) alive 0 U t ↔
    l+x ∈ back (env ω) alive s ((fun k => k-l) ⁻¹' U) t := by
  induction t generalizing x with
  | zero => simp [back]
  | succ t ih =>
    simp only [back,pred,alive,mem_setOf_eq,true_and,zero_add]
    apply exists_congr
    intro b
    rw [ih,show l + go x b = go (l+x) b by unfold go; omega]
    rfl
lemma D_shift (p : Params) (s t : ℕ) (l : ℤ) (j : ℕ) :
    P p (BE s t (Icc l (l+j-1))) = D p t j := by
  unfold D
  rw [← P_shift p s l _ (BE_meas 0 t _)]
  congr 1
  ext ω
  have eq : (fun k : ℤ => k-l) ⁻¹' Icc 0 ((j:ℤ)-1) = Icc l (l+j-1) := by
    ext k; simp only [mem_preimage,mem_Icc]; omega
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x-l,(back_shift ω s t l _ _).mpr ?_⟩
    rw [eq,show l+(x-l)=x by omega]; exact h
  · rintro ⟨x,h⟩
    have a := (back_shift ω s t l (Icc 0 ((j:ℤ)-1)) x).mp h
    rw [eq] at a
    exact ⟨_,a⟩
def reverseRow (t n : ℕ) := if n<t then t-1-n else n
lemma reverseRow_inj (t : ℕ) : Function.Injective (reverseRow t) := by
  intro i j h
  unfold reverseRow at h
  split_ifs at h <;> omega
lemma full_layer (p : Params) (t : ℕ) (y : ℤ) :
    P p {ω | y ∈ run (env ω) alive 0 univ t} = D p t 1 := by
  let R := fun ω : Omega => fun n => ω (reverseRow t n)
  have mp : (law p).map R = law p := Measure.map_infinitePi_infinitePi_of_inj (reverseRow_inj t)
  have me : Measurable R := by unfold R; fun_prop
  have eq : {ω : Omega | y ∈ run (env ω) alive 0 univ t} = R ⁻¹' BE 0 t {y} := by
    ext ω
    have a := dual (env ω) alive 0 t univ {y}
    rw [reverse_anc,univ_inter] at a
    have b := back_congr (revA (env ω) 0 t) (env (R ω)) (revK alive 0 t) alive 0 t {y}
      (fun i hi => by funext x; simp [revA,env,R,reverseRow,hi]) (fun _ _ => rfl)
    rw [b] at a
    simpa [BE,Set.Nonempty] using a
  rw [eq]
  have h : P p (R ⁻¹' BE 0 t {y}) = P p (BE 0 t {y}) := by
    unfold P
    simp only [measureReal_def]
    rw [← Measure.map_apply me (BE_meas _ _ _),mp]
  rw [h]
  simpa using D_shift p 0 t y 1
lemma D_zero (p : Params) (t : ℕ) : D p t 0 = 0 := by
  have e : ∀ ω : Omega, back (env ω) alive 0 ∅ t = ∅ := by
    intro ω
    induction t with
    | zero => rfl
    | succ t ih => rw [back,ih,pred_empty]
  unfold D
  rw [show Icc (0:ℤ) ((↑(0:ℕ):ℤ)-1) = ∅ from Icc_eq_empty_of_lt (by norm_num)]
  simp [BE,e,P_empty]
lemma D_init (p : Params) (j : ℕ) : D p 0 j = if j=0 then 0 else 1 := by
  split
  · subst j; exact D_zero p 0
  · have h : (Icc (0:ℤ) ((j:ℤ)-1)).Nonempty := ⟨0,le_rfl,by omega⟩
    simp [D,BE,back,h,P_univ]
lemma D_anti (p : Params) (j : ℕ) : Antitone (fun t => D p t j) := by
  apply antitone_nat_of_succ_le
  intro t
  apply P_mono
  rintro ω ⟨x,hx⟩
  rw [back] at hx
  obtain ⟨_,b,_,hb⟩ := hx
  exact ⟨_,hb⟩
end DK
