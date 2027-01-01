import Realizations
namespace CubeFacet
noncomputable section

def stdEval (a u : V3) : ℝ := ∑ j,a j*u j
def stdSupport (a : V3) : ℝ := ∑ j,|a j|
def stdPattern (p : Fin 3→Option Bool) : Set V3 :=
  {u | u∈StdCube ∧ ∀ j v,p j=some v→u j=(if v then 1 else -1)}
def coeffPattern (a : V3) : Fin 3→Option Bool :=
  fun j=>if 0<a j then some true else if a j<0 then some false else none
def StdExposed (G : Set V3) : Prop :=
  ∃ (a : V3) (r : ℝ), (∀ u∈StdCube,stdEval a u≤r) ∧ G={u | u∈StdCube ∧ stdEval a u=r}

lemma coord_bound {u : V3} (hu : u∈StdCube) (a : V3) (j : Fin 3) : a j*u j≤|a j| := by
  obtain ⟨hl,hh⟩ := hu j
  rcases le_or_gt 0 (a j) with h|h
  · rw [abs_of_nonneg h]
    simpa using mul_le_mul_of_nonneg_left hh h
  · rw [abs_of_neg h]
    have he := mul_le_mul_of_nonpos_left hl h.le
    linarith

lemma std_bound {u : V3} (hu : u∈StdCube) (a : V3) : stdEval a u≤stdSupport a :=
  Finset.sum_le_sum (fun j _=>coord_bound hu a j)

lemma support_attained (a : V3) : ∃ u∈StdCube,stdEval a u=stdSupport a := by
  let v : Bits := fun j=>decide (0≤a j)
  refine ⟨stdCorner v,stdCorner_mem v,?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : 0≤a j
  · simp [stdCorner,v,h,abs_of_nonneg h]
  · have hh := lt_of_not_ge h
    simp [stdCorner,v,h,abs_of_neg hh]

lemma std_max_pattern {u : V3} (hu : u∈StdCube) (a : V3) :
    stdEval a u=stdSupport a ↔ u∈stdPattern (coeffPattern a) := by
  constructor
  · intro h
    have hg : ∑ j,(|a j|-a j*u j)=0 := by
      rw [Finset.sum_sub_distrib,show ∑ j,|a j|=stdSupport a from rfl,
        show ∑ j,a j*u j=stdEval a u from rfl,h,sub_self]
    have he (j : Fin 3) : |a j|=a j*u j :=
      sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _=>sub_nonneg.mpr (coord_bound hu a i))).mp hg j (Finset.mem_univ _))
    refine ⟨hu,?_⟩
    intro j v hv
    by_cases hj : 0<a j
    · have hvt : v=true := by simpa [coeffPattern,hj] using hv.symm
      subst v
      simp only [if_true]
      have h := he j
      rw [abs_of_pos hj] at h
      exact (mul_left_cancel₀ hj.ne' (by simpa using h : a j*1=a j*u j)).symm
    · by_cases hj' : a j<0
      · have hvf : v=false := by simpa [coeffPattern,hj,hj'] using hv.symm
        subst v
        simp only [Bool.false_eq_true,if_false]
        have h := he j
        rw [abs_of_neg hj'] at h
        exact (mul_left_cancel₀ hj'.ne (by simpa using h : a j*(-1)=a j*u j)).symm
      · simp [coeffPattern,hj,hj'] at hv
  · intro h
    apply Finset.sum_congr rfl
    intro j hj
    rcases lt_trichotomy 0 (a j) with hj'|hj'|hj'
    · have he := h.2 j true (by simp [coeffPattern,hj'])
      simp [abs_of_pos hj',he]
    · simp [← hj']
    · have hh : ¬0<a j := by linarith
      have he := h.2 j false (by simp [coeffPattern,hh,hj'])
      simp [abs_of_neg hj',he]

lemma std_exposed_pattern {G : Set V3} (h : StdExposed G) (hne : G.Nonempty) :
    ∃ p,G=stdPattern p := by
  obtain ⟨a,r,hr,he⟩ := h
  obtain ⟨u,hu⟩ := hne
  have hue : u∈StdCube ∧ stdEval a u=r := by rw [he] at hu; exact hu
  obtain ⟨v,hv,hv'⟩ := support_attained a
  have h₁ := hr v hv
  rw [hv'] at h₁
  have h₂ := std_bound hue.1 a
  rw [hue.2] at h₂
  have hEq : r=stdSupport a := le_antisymm h₂ h₁
  refine ⟨coeffPattern a,?_⟩
  rw [he,hEq]
  ext w
  constructor
  · intro hw
    exact (std_max_pattern hw.1 a).mp hw.2
  · intro hw
    exact ⟨hw.1,(std_max_pattern hw.1 a).mpr hw⟩

lemma std_pattern_exposed (p : Fin 3→Option Bool) : StdExposed (stdPattern p) := by
  let a : V3 := fun j=>match p j with | none=>0 | some true=>1 | some false=> -1
  have hp : coeffPattern a=p := by
    funext j
    cases h:p j with
    | none => norm_num [coeffPattern,a,h]
    | some v => cases v <;> norm_num [coeffPattern,a,h]
  refine ⟨a,stdSupport a,fun _ hu=>std_bound hu a,?_⟩
  rw [← hp]
  ext u
  constructor
  · intro hu
    exact ⟨hu.1,(std_max_pattern hu.1 a).mpr hu⟩
  · intro hu
    exact (std_max_pattern hu.1 a).mp hu.2

def stdTrace (G : Set V3) : Set Bits := {u | stdCorner u∈G}

lemma trace_pattern (p : Fin 3→Option Bool) : stdTrace (stdPattern p)=patternCell p := by
  ext u
  constructor
  · intro h j v hv
    have he := h.2 j v hv
    cases hj:u j <;> cases v <;> norm_num [stdCorner,hj] at he <;> simp [hj]
  · intro h
    refine ⟨stdCorner_mem u,?_⟩
    intro j v hv
    rw [stdCorner,h j v hv]

lemma pattern_nonempty (p : Fin 3→Option Bool) : (patternCell p).Nonempty := by
  refine ⟨fun j=>(p j).getD false,?_⟩
  intro j v hv
  simp [hv]

lemma pattern_forces {p q : Fin 3→Option Bool} (h : patternCell p⊆patternCell q)
    {j : Fin 3} {v : Bool} (hq : q j=some v) : p j=some v := by
  classical
  by_contra hn
  let u : Bits := fun k=>if k=j then !v else (p k).getD false
  have hu : u∈patternCell p := by
    intro k w hw
    by_cases he : k=j
    · subst k
      have hw' : w≠v := fun hh=>hn (hh ▸ hw)
      cases w <;> cases v <;> simp [u] at hw' ⊢
    · simp [u,he,hw]
  have hv := h hu j v hq
  cases v <;> simp [u] at hv

lemma std_pattern_order {p q : Fin 3→Option Bool} (h : patternCell p⊆patternCell q) :
    stdPattern p⊆stdPattern q :=
  fun _ hu=>⟨hu.1,fun j v hv=>hu.2 j v (pattern_forces h hv)⟩

def StdFaces (G : Set V3) : Prop := G=∅ ∨ StdExposed G

lemma std_face_repr {G : Set V3} (hG : StdFaces G) : G=∅ ∨ ∃ p,G=stdPattern p := by
  rcases hG with h|h
  · exact Or.inl h
  · by_cases hn : G.Nonempty
    · exact Or.inr (std_exposed_pattern h hn)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)

lemma std_trace_faces {G : Set V3} (hG : StdFaces G) : CubeFaces (stdTrace G) := by
  rcases std_face_repr hG with rfl|⟨p,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p,trace_pattern p⟩

lemma std_trace_surj {S : Set Bits} (hS : CubeFaces S) :
    ∃ G : Set V3, StdFaces G ∧ stdTrace G=S := by
  rcases hS with rfl|⟨p,rfl⟩
  · exact ⟨∅,Or.inl rfl,rfl⟩
  · exact ⟨stdPattern p,Or.inr (std_pattern_exposed p),trace_pattern p⟩

lemma std_trace_order {F G : Set V3} (hF : StdFaces F) (hG : StdFaces G) :
    F⊆G ↔ stdTrace F⊆stdTrace G := by
  constructor
  · exact fun h x hx=>h hx
  · intro h
    rcases std_face_repr hF with rfl|⟨p,rfl⟩
    · exact Set.empty_subset _
    rcases std_face_repr hG with rfl|⟨q,rfl⟩
    · rw [trace_pattern] at h
      obtain ⟨u,hu⟩ := pattern_nonempty p
      exact False.elim (h hu)
    · rw [trace_pattern,trace_pattern] at h
      exact std_pattern_order h

def std_cube_lattice : {G : Set V3 // StdFaces G} ≃o {S : Set Bits // CubeFaces S} := by
  let f : {G : Set V3 // StdFaces G} → {S : Set Bits // CubeFaces S} :=
    fun G=>⟨stdTrace G.val,std_trace_faces G.property⟩
  have hi : Function.Injective f := by
    intro F G he
    apply Subtype.ext
    have he' := congrArg Subtype.val he
    exact Set.Subset.antisymm ((std_trace_order F.property G.property).mpr he'.le)
      ((std_trace_order G.property F.property).mpr he'.ge)
  have hs : Function.Surjective f := by
    intro S
    obtain ⟨G,hG,he⟩ := std_trace_surj S.property
    exact ⟨⟨G,hG⟩,Subtype.ext he⟩
  exact {Equiv.ofBijective f ⟨hi,hs⟩ with
    map_rel_iff' := fun {F G} => (std_trace_order F.property G.property).symm}

def actual_cube_lattice : {G : Set V // FFace G} ≃o {G : Set V3 // StdFaces G} :=
  cube_face_lattice.trans std_cube_lattice.symm

end
end CubeFacet
