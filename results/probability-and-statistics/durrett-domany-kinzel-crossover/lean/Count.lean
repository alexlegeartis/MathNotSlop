import MeasGraph
namespace DK
open Set MeasureTheory Finset
open scoped Classical
def allKeep (ω : Omega) : Omega := fun n x=>((ω n x).1,true)
lemma allKeep_meas : Measurable allKeep := by unfold allKeep; fun_prop
def modeKeep (k : Bool) (ω : Omega) : Keep := if k then keep ω else alive
def MR (k : Bool) (ω : Omega) (s t : ℕ) (S : Set ℤ) := run (env ω) (modeKeep k ω) s S t
lemma MR_mem_meas (k : Bool) (s t : ℕ) (S : Set ℤ) (y : ℤ) :
 MeasurableSet {ω | y ∈ MR k ω s t S} := by
 cases k
 · change MeasurableSet (allKeep ⁻¹' {ω | y∈run (env ω) (keep ω) s S t})
   exact allKeep_meas (run_mem_meas s t S y)
 · exact run_mem_meas s t S y
lemma MR_mem_dep (k : Bool) (s t : ℕ) (S : Set ℤ) (y : ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω=>decide (y∈MR k ω s t S)) := by
 intro ω ψ h
 cases k
 · change decide (y∈run (env (allKeep ω)) (keep (allKeep ω)) s S t) =
       decide (y∈run (env (allKeep ψ)) (keep (allKeep ψ)) s S t)
   have e := run_dep s t S (allKeep ω) (allKeep ψ) (by intro i hi; unfold allKeep; rw [h i hi])
   change run (env (allKeep ω)) (keep (allKeep ω)) s S t = run (env (allKeep ψ)) (keep (allKeep ψ)) s S t at e
   rw [e]
 · change decide (y∈run (env ω) (keep ω) s S t)=decide (y∈run (env ψ) (keep ψ) s S t)
   have e := run_dep s t S ω ψ h
   change run (env ω) (keep ω) s S t = run (env ψ) (keep ψ) s S t at e
   rw [e]
lemma MR_shift (k : Bool) (ω : Omega) (s t : ℕ) (x : ℤ) (S : Set ℤ) :
 MR k ω s t ((fun z=>x+z) '' S) =
 (fun z=>x+z) '' MR k (fun n y=>ω (s+n) (x+y)) 0 t S := by
 cases k
 · exact space_shift (allKeep ω) s t S x
 · exact space_shift ω s t S x
noncomputable def cone (S : Finset ℤ) (t : ℕ) : Finset ℤ := S.biUnion fun x=>Finset.Icc x (x+(t:ℤ))
lemma mem_cone (S : Finset ℤ) (t : ℕ) (y : ℤ) :
 y∈cone S t ↔ ∃ x∈S,x≤y ∧ y≤x+(t:ℤ) := by simp [cone,Finset.mem_Icc]
lemma run_loc (A : Medium) (K : Keep) (s t : ℕ) (S : Set ℤ) (y : ℤ)
 (hy : y∈run A K s S t) : ∃ x∈S,x≤y ∧ y≤x+(t:ℤ) := by
 induction t generalizing y with
 | zero => exact ⟨y,hy,by simp⟩
 | succ t ih =>
   obtain ⟨z,hz,b,hk,ha,rfl⟩ := hy
   obtain ⟨x,hx,hl,hr⟩ := ih z hz
   refine ⟨x,hx,?_,?_⟩ <;> cases b <;> simp [go] <;> omega
lemma MR_cone (k : Bool) (ω : Omega) (s t : ℕ) (S : Finset ℤ) :
 MR k ω s t (S:Set ℤ) ⊆ (cone S t:Set ℤ) := by
 intro y hy
 exact (mem_cone S t y).mpr (run_loc _ _ _ _ _ _ hy)
noncomputable def count (p : Params) (k : Bool) (s t : ℕ) (S : Finset ℤ) : ℝ :=
 ∑ y∈cone S t, P p {ω|y∈MR k ω s t (S:Set ℤ)}
lemma count_nn (p : Params) (k : Bool) (s t : ℕ) (S : Finset ℤ) : 0≤count p k s t S :=
 sum_nonneg fun _ _=>P_nn _ _
lemma count_on (p : Params) (k : Bool) (s t : ℕ) (S B : Finset ℤ)
 (h : ∀ ω, MR k ω s t (S:Set ℤ)⊆(B:Set ℤ)) :
 count p k s t S = ∑ y∈B, P p {ω|y∈MR k ω s t (S:Set ℤ)} := by
 unfold count
 let f := fun y => P p {ω|y∈MR k ω s t (S:Set ℤ)}
 have z (y : ℤ) (E : Finset ℤ) (hE : ∀ ω, MR k ω s t (S:Set ℤ)⊆(E:Set ℤ)) (hy : y∉E) : f y=0 := by
   unfold f
   rw [show {ω|y∈MR k ω s t (S:Set ℤ)} = ∅ by ext ω; simp; exact fun hm=>hy (hE ω hm),P_empty]
 have A : (∑ y∈cone S t,f y) = ∑ y∈cone S t ∪ B,f y := by
   apply sum_subset (subset_union_left)
   intro y hy hn; exact z y (cone S t) (fun ω=>MR_cone k ω s t S) hn
 have C : (∑ y∈B,f y) = ∑ y∈cone S t ∪ B,f y := by
   apply sum_subset (subset_union_right)
   intro y hy hn; exact z y B h hn
 exact A.trans C.symm
lemma member_shift (p : Params) (k : Bool) (s t : ℕ) (x y : ℤ) (S : Set ℤ) :
 P p {ω|x+y∈MR k ω s t ((fun z=>x+z) '' S)} =
 P p {ω|y∈MR k ω 0 t S} := by
 rw [← P_shift p s x _ (MR_mem_meas k 0 t S y)]
 congr 1; ext ω
 simp only [mem_setOf_eq,Set.mem_preimage,MR_shift,Set.mem_image,add_left_cancel_iff]
 simp
def translate (x : ℤ) : ℤ ↪ ℤ := ⟨fun z=>x+z,by intro a b h; exact add_left_cancel h⟩
@[simp] lemma translate_apply (x z : ℤ) : translate x z = x+z := rfl
lemma cone_translate (S : Finset ℤ) (t : ℕ) (x : ℤ) :
 cone (S.map (translate x)) t = (cone S t).map (translate x) := by
 ext y; simp only [mem_cone,mem_map,translate_apply]
 constructor
 · rintro ⟨z,⟨a,ha,rfl⟩,hl,hr⟩
   exact ⟨y-x,⟨a,ha,by omega,by omega⟩,by omega⟩
 · rintro ⟨z,⟨a,ha,hl,hr⟩,rfl⟩
   exact ⟨x+a,⟨a,ha,rfl⟩,by omega,by omega⟩
lemma count_shift (p : Params) (k : Bool) (s t : ℕ) (x : ℤ) (S : Finset ℤ) :
 count p k s t (S.map (translate x)) = count p k 0 t S := by
 unfold count
 rw [cone_translate,sum_map]
 apply sum_congr rfl
 intro y hy
 have h : ((S.map (translate x):Finset ℤ):Set ℤ) = (fun z=>x+z) '' (S:Set ℤ) := by
   ext z; simp only [Finset.mem_coe,Finset.mem_map,translate_apply,Set.mem_image]
 rw [h]
 exact member_shift p k s t x y S
lemma single_count_shift (p : Params) (k : Bool) (s t : ℕ) (x : ℤ) :
 count p k s t {x} = count p k 0 t {0} := by
 simpa using count_shift p k s t x {0}
lemma count_init (p : Params) (k : Bool) : count p k 0 0 {0} = 1 := by simp [count,cone,MR,run,P_univ]
lemma measurable_event (E : Set Omega) (he : MeasurableSet E) :
 Measurable (fun ω=>decide (ω∈E)) := by
 apply measurable_to_countable'
 intro b; cases b
 · rw [show (fun ω : Omega=>decide (ω∈E)) ⁻¹' {false}=Eᶜ by ext ω; simp]; exact he.compl
 · rw [show (fun ω : Omega=>decide (ω∈E)) ⁻¹' {true}=E by ext ω; simp]; exact he
lemma independent_events (p : Params) (s t : ℕ) (E F : Set Omega)
 (he : MeasurableSet E) (hf : MeasurableSet F)
 (hE : depends (range s) (fun ω=>decide (ω∈E)))
 (hF : depends (Ico s (s+t)) (fun ω=>decide (ω∈F))) :
 P p (E∩F)=P p E*P p F := by
 have h := future_independent p s t _ (measurable_event E he) hE F hf hF true
 have eq : {ω|decide (ω∈E)=true}=E := by ext ω; simp
 rw [eq] at h; exact h
lemma single_semigroup (p : Params) (k : Bool) (t u : ℕ) :
 count p k 0 (t+u) {0} ≤ count p k 0 t {0} * count p k 0 u {0} := by
 let B := cone ({0}:Finset ℤ) t
 let D := cone ({0}:Finset ℤ) (t+u)
 let E := fun x => {ω | x∈MR k ω 0 t ({0}:Set ℤ)}
 let H := fun x y => {ω | y∈MR k ω t u ({x}:Set ℤ)}
 have hm (y : ℤ) : {ω|y∈MR k ω 0 (t+u) ({0}:Set ℤ)} ⊆ ⋃ x∈B,E x∩H x y := by
   intro ω h
   change y∈run (env ω) (modeKeep k ω) 0 ({0}:Set ℤ) (t+u) at h
   rw [run_add,Nat.zero_add] at h
   let U := run (env ω) (modeKeep k ω) 0 ({0}:Set ℤ) t
   change y∈run (env ω) (modeKeep k ω) t U u at h
   have e : U = ⋃ x:U, ({(x:ℤ)}:Set ℤ) := by ext z; simp
   rw [e,run_iUnion] at h
   obtain ⟨x,hx⟩ := mem_iUnion.mp h
   have hx0 : x.val ∈ MR k ω 0 t (↑({0}:Finset ℤ):Set ℤ) := by simpa [MR,U] using x.property
   exact mem_iUnion.mpr ⟨x.val,mem_iUnion.mpr ⟨MR_cone k ω 0 t {0} hx0,x.property,hx⟩⟩
 have ind (x y : ℤ) : P p (E x∩H x y)=P p (E x)*P p (H x y) :=
   independent_events p t u _ _ (MR_mem_meas k 0 t _ _) (MR_mem_meas k t u _ _)
      (by simpa [E] using MR_mem_dep k 0 t ({0}:Set ℤ) x) (by simpa [H] using MR_mem_dep k t u ({x}:Set ℤ) y)
 have eq (x : ℤ) (hx : x∈B) :
 ∑ y∈D,P p (H x y)=count p k t u {x} := by
   symm
   rw [count_on p k t u {x} D]
   · simp [H]
   intro ω y hy
   have hh := (mem_cone _ _ _).mp (MR_cone k ω t u {x} hy)
   have hh' := (mem_cone _ _ _).mp hx
   simp only [Finset.mem_singleton] at hh hh'
   obtain ⟨z,rfl,h1,h2⟩ := hh
   obtain ⟨z,hz,h3,h4⟩ := hh'
   subst z
   apply (mem_cone _ _ _).mpr
   exact ⟨0,by simp,by omega,by push_cast; omega⟩
 rw [count]
 simp only [Finset.coe_singleton]
 change ∑ y∈D,P p {ω|y∈MR k ω 0 (t+u) ({0}:Set ℤ)} ≤ _
 calc
   _ ≤ ∑ y∈D, ∑ x∈B,P p (E x)*P p (H x y) := by
      apply sum_le_sum; intro y hy
      exact (P_mono p (hm y)).trans ((P_finite_union_le p B _).trans_eq (sum_congr rfl fun x _=>ind x y))
   _ = ∑ x∈B, P p (E x)*count p k 0 u {0} := by
      rw [sum_comm]
      apply sum_congr rfl; intro x hx
      rw [← mul_sum,eq x hx,single_count_shift]
   _ = _ := by simp only [count,B,E,Finset.coe_singleton,sum_mul]
end DK
