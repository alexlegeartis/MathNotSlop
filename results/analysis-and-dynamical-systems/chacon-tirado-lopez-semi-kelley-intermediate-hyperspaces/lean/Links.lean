import Geometry
namespace Spiral
open Set TopologicalSpace
noncomputable section

def partialSeg (f : ℝ→P) (hf : Continuous f) (a b u : ℝ) : H :=
  segment f hf a (a+(b-a)*u)
theorem partial_cont (f : ℝ→P) (hf : Continuous f) (a b : ℝ) :
    Continuous (partialSeg f hf a b) :=
  (segment_cont f hf).comp (show Continuous (fun u:ℝ => (a,a+(b-a)*u)) by fun_prop)
theorem partial_zero (f : ℝ→P) (hf : Continuous f) (a b : ℝ) :
    partialSeg f hf a b 0={f a} := by
  simp [partialSeg,segment_same]
theorem partial_one (f : ℝ→P) (hf : Continuous f) (a b : ℝ) :
    partialSeg f hf a b 1=segment f hf a b := by
  unfold partialSeg
  congr 1
  ring
theorem partial_subset (f : ℝ→P) (hf : Continuous f) (a b : ℝ) {u : ℝ} (hu : u∈Icc 0 1) :
    (partialSeg f hf a b u : Set P)⊆segment f hf a b := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  refine (segment_mem _ _ _ _ _).mpr ⟨u*v,⟨mul_nonneg hu.1 hv.1,by simpa using mul_le_mul hu.2 hv.2 hv.1 (by norm_num : (0:ℝ)≤1)⟩,?_⟩
  congr 1
  ring

def link (f g : ℝ→P) (hf : Continuous f) (hg : Continuous g) (a b d e : ℝ) : Set H :=
  family (fun u => segment f hf a b ⊔ partialSeg g hg d e u) 0 1 ∪
  family (fun u => segment g hg d e ⊔ partialSeg f hf a b u) 0 1

theorem link_compact (f g : ℝ→P) (hf : Continuous f) (hg : Continuous g) (a b d e : ℝ) :
    IsCompact (link f g hf hg a b d e) :=
  (family_compact (continuous_const.sup (partial_cont g hg d e)) _ _).union
    (family_compact (continuous_const.sup (partial_cont f hf a b)) _ _)

theorem link_union_mem (f g : ℝ→P) (hf : Continuous f) (hg : Continuous g) (a b d e : ℝ) :
    segment f hf a b ⊔ segment g hg d e∈
      family (fun u => segment f hf a b ⊔ partialSeg g hg d e u) 0 1 ∩
      family (fun u => segment g hg d e ⊔ partialSeg f hf a b u) 0 1 := by
  constructor
  · exact ⟨1,by norm_num,by simp only [partial_one] at *⟩
  · exact ⟨1,by norm_num,by simp only [partial_one,sup_comm]⟩

theorem link_connected (f g : ℝ→P) (hf : Continuous f) (hg : Continuous g) (a b d e : ℝ) :
    IsConnected (link f g hf hg a b d e) := by
  apply IsConnected.union ⟨_,link_union_mem f g hf hg a b d e⟩
  · exact family_connected (continuous_const.sup (partial_cont g hg d e)) (by norm_num)
  · exact family_connected (continuous_const.sup (partial_cont f hf a b)) (by norm_num)

theorem link_left_mem {f g : ℝ→P} {hf : Continuous f} {hg : Continuous g} {a b d e : ℝ}
    (h : f a=g d) : segment f hf a b∈link f g hf hg a b d e := by
  apply Or.inl
  refine ⟨0,by norm_num,?_⟩
  change segment f hf a b ⊔ partialSeg g hg d e 0=segment f hf a b
  rw [partial_zero,←h]
  apply sup_eq_left.mpr
  intro p hp
  have H : p=f a := (NonemptyCompacts.mem_singleton _ _).mp hp
  rw [H]
  exact segment_start _ _ _ _
theorem link_right_mem {f g : ℝ→P} {hf : Continuous f} {hg : Continuous g} {a b d e : ℝ}
    (h : f a=g d) : segment g hg d e∈link f g hf hg a b d e := by
  apply Or.inr
  refine ⟨0,by norm_num,?_⟩
  change segment g hg d e ⊔ partialSeg f hf a b 0=segment g hg d e
  rw [partial_zero,h]
  apply sup_eq_left.mpr
  intro p hp
  have H : p=g d := (NonemptyCompacts.mem_singleton _ _).mp hp
  rw [H]
  exact segment_start _ _ _ _

theorem link_structure {f g : ℝ→P} {hf : Continuous f} {hg : Continuous g} {a b d e : ℝ}
    {A : H} (h : A∈link f g hf hg a b d e) :
    (A:Set P)⊆(segment f hf a b:Set P)∪segment g hg d e ∧
    ((segment f hf a b:Set P)⊆A ∨ (segment g hg d e:Set P)⊆A) := by
  rcases h with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · refine ⟨union_subset subset_union_left ((partial_subset g hg _ _ hu).trans subset_union_right),Or.inl subset_union_left⟩
  · refine ⟨union_subset subset_union_right ((partial_subset f hf _ _ hu).trans subset_union_left),Or.inr subset_union_left⟩

theorem link_in_C {f g : ℝ→P} {hf : Continuous f} {hg : Continuous g} {a b d e : ℝ}
    (h : f a=g d) (hF : segment f hf a b∈Cset) (hG : segment g hg d e∈Cset) :
    link f g hf hg a b d e⊆Cset := by
  intro A hA
  have H := link_structure hA
  have hs : (A:Set P)⊆X := H.1.trans (union_subset hF.2 hG.2)
  refine ⟨?_,hs⟩
  rcases hA with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · change IsConnected ((segment f hf a b:Set P)∪partialSeg g hg d e u)
    exact IsConnected.union ⟨f a,segment_start _ _ _ _,by rw [h]; exact segment_start _ _ _ _⟩
      (segment_connected _ _ _ _) (segment_connected _ _ _ _)
  · change IsConnected ((segment g hg d e:Set P)∪partialSeg f hf a b u)
    exact IsConnected.union ⟨g d,segment_start _ _ _ _,by rw [←h]; exact segment_start _ _ _ _⟩
      (segment_connected _ _ _ _) (segment_connected _ _ _ _)

theorem angle_eq_of_between {A E F : H} {a : ℝ}
    (hA : (A:Set P)⊆(E:Set P)∪F)
    (hh : (E:Set P)⊆A ∨ (F:Set P)⊆A)
    (hE : angleImage E=circularArc a) (hF : angleImage F=circularArc a) :
    angleImage A=circularArc a := by
  apply NonemptyCompacts.ext
  ext z
  change z∈angleImage A ↔ z∈circularArc a
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
    rcases hA hp with h|h
    · rw [←hE]; exact (angleImage_mem _ _).mpr ⟨p,h,rfl⟩
    · rw [←hF]; exact (angleImage_mem _ _).mpr ⟨p,h,rfl⟩
  · intro hz
    rcases hh with H|H
    · rw [←hE] at hz
      obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
      exact (angleImage_mem _ _).mpr ⟨p,H hp,rfl⟩
    · rw [←hF] at hz
      obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
      exact (angleImage_mem _ _).mpr ⟨p,H hp,rfl⟩

def startLink (s : Bool) (m : ℕ) : Set H :=
  link (ringF s m) (outTurn s m) (ringF_cont _ _) (outTurn_cont _ _) 0 ell 0 ell
def endLink (s : Bool) (m : ℕ) : Set H :=
  link (outTurn s m) (ringF s (m+1)) (outTurn_cont _ _) (ringF_cont _ _) 1 (1-ell) 1 (1-ell)

theorem startLink_ends (s : Bool) (m : ℕ) :
    AArc s m 0∈startLink s m ∧ BArc s m 0∈startLink s m := by
  constructor
  · simpa [AArc,startLink] using (link_left_mem (hf:=ringF_cont s m) (hg:=outTurn_cont s m) (b:=ell) (e:=ell) (link_start s m))
  · simpa [BArc,startLink] using (link_right_mem (hf:=ringF_cont s m) (hg:=outTurn_cont s m) (b:=ell) (e:=ell) (link_start s m))
theorem segment_endB (s : Bool) (m : ℕ) :
    segment (outTurn s m) (outTurn_cont s m) 1 (1-ell)=BArc s m (1-ell) := by
  rw [segment_rev]
  unfold BArc
  congr 1
  ring
theorem segment_endA (s : Bool) (m : ℕ) :
    segment (ringF s (m+1)) (ringF_cont s (m+1)) 1 (1-ell)=AArc s (m+1) (1-ell) := by
  rw [segment_rev]
  unfold AArc
  congr 1
  ring
theorem endLink_ends (s : Bool) (m : ℕ) :
    BArc s m (1-ell)∈endLink s m ∧ AArc s (m+1) (1-ell)∈endLink s m := by
  rw [←segment_endB,←segment_endA]
  exact ⟨link_left_mem (link_end s m),link_right_mem (link_end s m)⟩

theorem startLink_structure {s : Bool} {m : ℕ} {A : H} (h : A∈startLink s m) :
    (A:Set P)⊆(AArc s m 0:Set P)∪BArc s m 0 ∧
    ((AArc s m 0:Set P)⊆A ∨ (BArc s m 0:Set P)⊆A) := by
  simpa [AArc,BArc] using link_structure h
theorem endLink_structure {s : Bool} {m : ℕ} {A : H} (h : A∈endLink s m) :
    (A:Set P)⊆(BArc s m (1-ell):Set P)∪AArc s (m+1) (1-ell) ∧
    ((BArc s m (1-ell):Set P)⊆A ∨ (AArc s (m+1) (1-ell):Set P)⊆A) := by
  simpa only [segment_endB,segment_endA] using link_structure h

theorem startLink_C (s : Bool) (m : ℕ) : startLink s m⊆Cset := by
  unfold startLink
  apply link_in_C (link_start s m)
  · simpa [AArc] using A_in_C s m 0
  · simpa [BArc] using B_in_C s m (show 0≤(0:ℝ) from le_rfl)
theorem endLink_C (s : Bool) (m : ℕ) : endLink s m⊆Cset := by
  apply link_in_C (link_end s m)
  · rw [segment_endB]; exact B_in_C s m (by norm_num [ell])
  · rw [segment_endA]; exact A_in_C s (m+1) _

theorem bridge_seg_C : segment bridge bridge_cont 0 1∈Cset := by
  apply segment_in_C
  intro u hu
  exact Or.inr ⟨u,hu,by congr 1; ring⟩

def bridgeLink (s : Bool) : Set H :=
  link (ringF s 0) bridge (ringF_cont _ _) bridge_cont 0 ell (if s then 0 else 1) (if s then 1 else 0)
theorem bridge_link_eq (s : Bool) :
    ringF s 0 0=bridge (if s then 0 else 1) := by
  cases s
  · exact bridge_end.symm
  · exact bridge_start.symm
theorem bridge_segment_eq (s : Bool) :
    segment bridge bridge_cont (if s then 0 else 1) (if s then 1 else 0)=segment bridge bridge_cont 0 1 := by
  cases s
  · exact segment_rev _ _ _ _
  · rfl
theorem bridgeLink_contains (s : Bool) :
    AArc s 0 0∈bridgeLink s ∧ segment bridge bridge_cont 0 1∈bridgeLink s := by
  constructor
  · simpa [AArc,bridgeLink] using (link_left_mem (hf:=ringF_cont s 0) (hg:=bridge_cont) (b:=ell) (e:=if s then 1 else 0) (bridge_link_eq s))
  · rw [←bridge_segment_eq s]; exact link_right_mem (bridge_link_eq s)
theorem bridgeLink_C (s : Bool) : bridgeLink s⊆Cset := by
  unfold bridgeLink
  apply link_in_C (bridge_link_eq s)
  · simpa [AArc] using A_in_C s 0 0
  · rw [bridge_segment_eq]; exact bridge_seg_C

def K0 : Set H := bridgeLink false ∪ bridgeLink true
theorem K0_compact : IsCompact K0 := (link_compact ..).union (link_compact ..)
theorem K0_connected : IsConnected K0 :=
  IsConnected.union ⟨_,(bridgeLink_contains false).2,(bridgeLink_contains true).2⟩ (link_connected ..) (link_connected ..)
theorem K0_C : K0⊆Cset := union_subset (bridgeLink_C _) (bridgeLink_C _)
theorem K0_rad {A : H} (hA : A∈K0) (s : Bool) (p : P) (hp : p∈A) :
    1+c≤rad s p ∧ rad s p≤3-c := by
  obtain ⟨side,hside⟩ : ∃ side : Bool, A∈bridgeLink side := by
    rcases hA with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have H := (link_structure hside).1 hp
  rw [bridge_segment_eq] at H
  rcases H with h|h
  · have H' := A_rad (show p∈AArc side 0 0 by simpa [AArc] using h)
    have he : radiusOffset (((0:ℕ):ℝ)+1)=c := by simp [radiusOffset]
    rw [he] at H'
    by_cases hs : s=side
    · subst s; constructor <;> linarith [c_lt]
    · have hs' : s= !side := by cases s <;> cases side <;> simp_all
      rw [hs',rad_other,H']
      constructor <;> linarith [c_lt]
  · obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp h
    simpa using bridge_bounds hu s

#print axioms link_in_C
#print axioms K0_connected
end
end Spiral
