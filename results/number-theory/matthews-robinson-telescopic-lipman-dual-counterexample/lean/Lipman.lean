import Base

namespace MR
open Set
noncomputable section

lemma lipman_S : lipman S=pairGen 3 77 := by
  rw [lipman,mult_S,atom_S_eq]
  change gen ({77} ∪ ((fun a:ℕ=>a-77) '' gens4))=gen {3,77}
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rcases hx with hx|⟨a,ha,rfl⟩
    · simp at hx
      subst x
      exact mem_generators (by simp)
    · simp [gens4] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact (mem_pair_iff 3 77 _).mpr ⟨0,0,by norm_num⟩
      · exact (mem_pair_iff 3 77 _).mpr ⟨1,0,by norm_num⟩
      · exact (mem_pair_iff 3 77 _).mpr ⟨21,0,by norm_num⟩
      · exact (mem_pair_iff 3 77 _).mpr ⟨56,0,by norm_num⟩
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact mem_generators (Or.inr ⟨80,by simp [gens4],by norm_num⟩)
    · exact mem_generators (Or.inl (by simp))

lemma lipman_pair3 (b:ℕ) (hb:3<b) (hb3:¬3∣b) :
    lipman (pairGen 3 b)=pairGen 3 (b-3):=by
  rw [lipman,mult_pair3 b hb,pair3_atoms b hb hb3]
  change gen ({3} ∪ ((fun a:ℕ=>a-3) '' {3,b}))=gen {3,b-3}
  apply le_antisymm
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    rcases hx with hx|⟨a,ha,rfl⟩
    · simp at hx
      subst x
      exact mem_generators (by simp)
    · simp at ha
      rcases ha with h|h
      · simpa [h] using (gen {3,b-3}).zero_mem
      · rw [h]
        exact mem_generators (by simp)
  · apply AddSubmonoid.closure_le.mpr
    intro x hx
    simp at hx
    rcases hx with h|h
    · rw [h]
      exact mem_generators (Or.inl (by simp))
    · rw [h]
      exact mem_generators (Or.inr ⟨b,by simp,rfl⟩)

lemma Lsucc_formula (i:ℕ) (hi:i≤16) : Liter S (i+1)=pairGen 3 (77-3*i) := by
  induction i with
  | zero=>simpa [Liter] using lipman_S
  | succ i ih=>
    rw [Liter,ih (by omega),lipman_pair3 _ (by omega) (by omega)]
    congr 1 <;> omega

theorem L_formula (i:ℕ) (hi:1≤i) (hi':i≤17) :
    Liter S i=pairGen 3 (80-3*i) := by
  have E:i=(i-1)+1:=by omega
  calc
    Liter S i = Liter S ((i-1)+1):=congrArg (Liter S) E
    _ = pairGen 3 (77-3*(i-1)):=Lsucc_formula _ (by omega)
    _ = pairGen 3 (80-3*i):=by congr 1;omega

lemma L17_excludes49 : 49∉Liter S 17 := by
  rw [L_formula 17 (by decide) (by decide), mem_pair_iff]
  rintro ⟨x,y,h⟩
  change 49=3*x+29*y at h
  have H:y≤1:=by omega
  omega

/-- Exact source definition: a minimal generating order (not necessarily
    increasing) whose normalized added generator belongs to the preceding
    normalized prefix semigroup. -/
def genList (l:List ℕ) : AddSubmonoid ℕ := gen {n|n∈l}
def prefixGcd (l:List ℕ) (i:ℕ) : ℕ := (l.take i).foldl Nat.gcd 0
def MinimalList (T:AddSubmonoid ℕ) (l:List ℕ) : Prop :=
  l.Nodup ∧ genList l=T ∧ ∀ g∈l,Atom T g
def TelescopicOrder (T:AddSubmonoid ℕ) (l:List ℕ) : Prop :=
  MinimalList T l ∧ ∀ i:ℕ,i+1<l.length →
    l[i+1]! / prefixGcd l (i+2) ∈
      genList ((l.take (i+1)).map (fun a=>a / prefixGcd l (i+1)))
def Telescopic (T:AddSubmonoid ℕ) : Prop := ∃ l:List ℕ,TelescopicOrder T l

def orderS : List ℕ := [140,245,77,80]

lemma gcds_S :
    prefixGcd orderS 1=140 ∧ prefixGcd orderS 2=35 ∧
    prefixGcd orderS 3=7 ∧ prefixGcd orderS 4=1 := by decide

lemma minimalOrderS : MinimalList S orderS := by
  refine ⟨by decide,?_,?_⟩
  · unfold genList S
    congr 1
    ext x
    simp [orderS,gens4]
    tauto
  · intro g hg
    change g∈atoms S
    rw [atom_S_eq]
    simpa [orderS,gens4,or_comm,or_left_comm,or_assoc] using hg

lemma telescopicOrderS : TelescopicOrder S orderS := by
  refine ⟨minimalOrderS,?_⟩
  intro i hi
  have E:i=0∨i=1∨i=2:=by
    simp [orderS] at hi
    omega
  rcases E with rfl|rfl|rfl
  · change 7∈gen {n:ℕ|n∈[1]}
    simpa using gen_mul_mem (G:={n:ℕ|n∈[1]}) (a:=1) (by simp) 7
  · change 11∈gen {n:ℕ|n∈[4,7]}
    have H4:4∈gen {n:ℕ|n∈[4,7]}:=mem_generators (by simp)
    have H7:7∈gen {n:ℕ|n∈[4,7]}:=mem_generators (by simp)
    exact (gen {n:ℕ|n∈[4,7]}).add_mem H4 H7
  · change 80∈gen {n:ℕ|n∈[20,35,11]}
    exact gen_mul_mem (G:={n:ℕ|n∈[20,35,11]}) (a:=20) (by simp) 4

lemma S_telescopic : Telescopic S:=⟨orderS,telescopicOrderS⟩

end
end MR

