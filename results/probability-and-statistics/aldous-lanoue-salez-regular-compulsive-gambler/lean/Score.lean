import Anchor
open Finset
open scoped BigOperators
namespace ALS

variable {E Ω : Type} [DecidableEq E] [Fintype Ω]
variable {m N : ℕ} [NeZero m]

/-- We retain root runs l≤11, improvements for l≤5,k≤4, and N later
positions for each estimate. All index sets are genuinely finite. -/
abbrev RootIdx := Fin 11 × Bool × Fin 11
abbrev BaseIdx N := Fin 11 × Bool × Fin N
abbrev GainIdx N := Fin 5 × Fin 4 × Bool × Fin N
abbrev Contrib N := RootIdx ⊕ (BaseIdx N ⊕ GainIdx N)

def runLen : Contrib N→ℕ
  | .inl a => a.1.val+1
  | .inr (.inl a) => a.1.val+1
  | .inr (.inr a) => a.1.val+1

def rootColor : Contrib N→Bool
  | .inl a => a.2.1
  | .inr (.inl a) => a.2.1
  | .inr (.inr a) => a.2.2.1

def place : Contrib N→ℕ
  | .inl a => a.2.2.val
  | .inr (.inl a) => a.1.val+2+a.2.2.val
  | .inr (.inr a) => a.1.val+1+(a.2.1.val+1)+1+a.2.2.2.val

def dest (m : ℕ) [NeZero m] (z : Contrib N) : Fin m := idx m (place z)

theorem place_lt (hm : N+16≤m) (z : Contrib N) : place z<m := by
  rcases z with a|a <;> try rcases a with a|a <;> simp only [place] <;> omega

theorem dest_val (hm : N+16≤m) (z : Contrib N) : (dest m z).val=place z := idx_val (place_lt hm z)

noncomputable def active (G : LocalModel m E Ω) (ω : Ω) (z : Contrib N) : Prop :=
  match z with
  | .inl a =>
    RunPrefix G.w (a.1.val+1) a.2.1 ∧ a.2.2.val<a.1.val+1
  | .inr (.inl a) =>
    RunPrefix G.w (a.1.val+1) a.2.1 ∧ G.w (dest m z)=a.2.1 ∧
      baseEvent G.keys (G.time ω) (roots m (a.1.val+1)) (oppIn G.w a.2.1 0 (dest m z).val) (dest m z)
  | .inr (.inr a) =>
    ReturnPrefix G.w (a.1.val+1) (a.2.1.val+1) a.2.2.1 ∧ G.w (dest m z)=a.2.2.1 ∧
      gainEvent G.keys (G.time ω) (roots m (a.1.val+1))
        (interval m (a.1.val+1) (a.1.val+1+(a.2.1.val+1)))
        (oppIn G.w a.2.2.1 (a.1.val+1+(a.2.1.val+1)+1) (dest m z).val)
        (idx m (a.1.val+1+(a.2.1.val+1))) (dest m z)

theorem active_run {G : LocalModel m E Ω} {ω : Ω} {z : Contrib N} (h : active G ω z) :
    RunPrefix G.w (runLen z) (rootColor z) := by
  rcases z with a|a
  · exact h.1
  · rcases a with a|a
    · exact h.1
    · exact h.1.1

theorem active_survive (G : LocalModel m E Ω) (hm : N+16≤m) (ω : Ω)
    {z : Contrib N} (h : active G ω z) : dest m z∈G.alive ω := by
  rcases z with a|a
  · apply root_alive G h.1 ω
    rw [mem_roots,dest_val hm]
    exact h.2
  · rcases a with a|a
    · exact base_alive G h.1 ω h.2.1 h.2.2
    · apply improved_alive G h.1 ω h.2.1 _ h.2.2.1
      rw [dest_val hm]
      simp only [place]
      omega

theorem base_gain_conflict (G : LocalModel m E Ω) {ω : Ω} {l k c} {y : Fin m}
    (h : ReturnPrefix G.w l k c) (hy : l+k<y.val)
    (hb : baseEvent G.keys (G.time ω) (roots m l) (oppIn G.w c 0 y.val) y)
    (hg : gainEvent G.keys (G.time ω) (roots m l) (interval m l (l+k))
      (oppIn G.w c (l+k+1) y.val) (idx m (l+k)) y) : False := by
  rw [opp_split_return h hy] at hb
  exact hg.2 hb

/-- Prefix uniqueness and the explicit exclusion of the baseline event from
the gain give no double count, even where candidate windows overlap. -/
theorem active_injective (G : LocalModel m E Ω) (hm : N+16≤m) (ω : Ω) :
    Set.InjOn (dest m : Contrib N→Fin m) {z | active G ω z} := by
  intro z hz z' hz' hd
  have hp : place z=place z' := (dest_val hm z).symm.trans ((congrArg Fin.val hd).trans (dest_val hm z'))
  obtain ⟨hl,hc⟩ := run_unique (active_run hz) (active_run hz')
  change active G ω z at hz
  change active G ω z' at hz'
  rcases z with ⟨l,c,i⟩|⟨a⟩ <;> rcases z' with ⟨l',c',i'⟩|b
  · simp only [runLen,rootColor,place] at hl hc hp
    have e1 : l=l' := Fin.ext (by omega)
    have e2 : i=i' := Fin.ext hp
    subst l'; subst c'; subst i'
    rfl
  · rcases b with ⟨l',c',j'⟩|⟨l',k',c',j'⟩
    · have hlt : i.val<l.val+1 := hz.2
      simp only [runLen,place,Prod.fst,Prod.snd] at hl hp
      omega
    · have hlt : i.val<l.val+1 := hz.2
      simp only [runLen,place,Prod.fst,Prod.snd] at hl hp
      omega
  · rcases a with ⟨l,c,j⟩|⟨l,k,c,j⟩
    · have hlt : i'.val<l'.val+1 := hz'.2
      simp only [runLen,place,Prod.fst,Prod.snd] at hl hp
      omega
    · have hlt : i'.val<l'.val+1 := hz'.2
      simp only [runLen,place,Prod.fst,Prod.snd] at hl hp
      omega
  · rcases a with ⟨l,c,j⟩|⟨l,k,c,j⟩ <;> rcases b with ⟨l',c',j'⟩|⟨l',k',c',j'⟩
    · simp only [runLen,rootColor,place] at hl hc hp
      have e1 : l=l' := Fin.ext (by omega)
      have e2 : j=j' := Fin.ext (by omega)
      subst l'; subst c'; subst j'
      rfl
    · simp only [runLen,rootColor] at hl hc
      have hret := hz'.1
      have hgt : l'.val+1+(k'.val+1)<(dest m (.inr (.inr (l',k',c',j')):Contrib N)).val := by
        rw [dest_val hm]; simp only [place]; omega
      have hb := hz.2.2
      rw [hd] at hb
      exact (base_gain_conflict G hret hgt (by simpa only [hl,hc] using hb) hz'.2.2).elim
    · simp only [runLen,rootColor] at hl hc
      have hret := hz.1
      have hgt : l.val+1+(k.val+1)<(dest m (.inr (.inr (l,k,c,j)):Contrib N)).val := by
        rw [dest_val hm]; simp only [place]; omega
      have hb := hz'.2.2
      rw [← hd] at hb
      exact (base_gain_conflict G hret hgt (by simpa only [←hl,←hc] using hb) hz.2.2).elim
    · obtain ⟨hl',hk',hc'⟩ := return_unique hz.1 hz'.1
      simp only [Prod.fst,Prod.snd] at hl' hk' hc'
      simp only [place,Prod.fst,Prod.snd] at hp
      have e1 : l=l' := Fin.ext (by omega)
      have e2 : k=k' := Fin.ext (by omega)
      have e3 : j=j' := Fin.ext (by omega)
      subst l'; subst k'; subst c'; subst j'
      rfl

theorem contribution_count (G : LocalModel m E Ω) (hm : N+16≤m) (ω : Ω) :
    ∑ z : Contrib N, ind (active G ω z) ≤ (G.alive ω).card := by
  classical
  let S : Finset (Contrib N) := univ.filter (active G ω)
  have hc : S.card ≤ (G.alive ω).card := by
    apply Finset.card_le_card_of_injOn (dest m)
    · intro z hz
      exact active_survive G hm ω (mem_filter.mp hz).2
    · intro z hz z' hz' h
      exact active_injective G hm ω (mem_filter.mp hz).2 (mem_filter.mp hz').2 h
  have he : ∑ z : Contrib N, ind (active G ω z) = (S.card:ℝ) := by
    unfold ind
    rw [Finset.sum_boole]
  rw [he]
  exact_mod_cast hc

/-- Pure word lower contribution for a single counted target. It is not
defined in terms of actual terminal survival, only the word and clock fractions. -/
noncomputable def wordTerm (w : Fin m→Bool) (z : Contrib N) : ℝ := by
  classical
  exact match z with
  | .inl a => ind (RunPrefix w (a.1.val+1) a.2.1 ∧ a.2.2.val<a.1.val+1)
  | .inr (.inl a) =>
    if RunPrefix w (a.1.val+1) a.2.1 ∧ w (dest m z)=a.2.1 then
      q (a.1.val+1) * q (a.1.val+1) ^ (oppIn w a.2.1 (a.1.val+2) (dest m z).val).card else 0
  | .inr (.inr a) =>
    if ReturnPrefix w (a.1.val+1) (a.2.1.val+1) a.2.2.1 ∧ w (dest m z)=a.2.2.1 then
      p (a.1.val+1)^(a.2.1.val+1) *
        (q (a.1.val+2)^(oppIn w a.2.2.1 (a.1.val+1+(a.2.1.val+1)+1) (dest m z).val).card -
         q (a.1.val+1)^(oppIn w a.2.2.1 (a.1.val+1+(a.2.1.val+1)+1) (dest m z).val).card)
    else 0

noncomputable def wordLower (N : ℕ) (w : Fin m→Bool) : ℝ := ∑ z : Contrib N, wordTerm w z

theorem root_nonempty {l : ℕ} (hl : 0<l) (hlm : l≤m) : (roots m l).Nonempty :=
  Finset.card_pos.mp (by rw [roots_card hlm]; exact hl)

theorem contribution_probability (G : LocalModel m E Ω) (d : Law Ω)
    (hrace : IndependentRaces d G.time) (hm : N+16≤m) (z : Contrib N) :
    prob d (fun ω=>active G ω z)=wordTerm G.w z := by
  classical
  rcases z with ⟨l,c,i⟩|a
  · simp only [active,wordTerm,prob]
    exact exp_const _ _
  · rcases a with ⟨l,c,j⟩|⟨l,k,c,j⟩
    · let y := dest m (.inr (.inl (l,c,j)):Contrib N)
      have hyv : y.val=l.val+2+j.val := dest_val hm _
      by_cases h : RunPrefix G.w (l.val+1) c ∧ G.w y=c
      · have he : ∀ ω, active G ω (.inr (.inl (l,c,j))) ↔
            baseEvent G.keys (G.time ω) (roots m (l.val+1)) (oppIn G.w c 0 y.val) y := by
          intro ω
          change (RunPrefix G.w (l.val+1) c ∧ G.w y=c ∧ _) ↔ _
          simp [h.1,h.2,y]
        rw [prob_congr d he,base_prob G.keys d G.time hrace _ _ _
          (root_nonempty (by omega) (by omega)) ?_ ?_]
        · have hs : oppIn G.w c 0 y.val = insert (idx m (l.val+1)) (oppIn G.w c (l.val+2) y.val) :=
            opp_split_first h.1 (by omega)
          have hni : idx m (l.val+1)∉oppIn G.w c (l.val+2) y.val := by
            simp only [mem_oppIn,idx_val h.1.2.1]; omega
          rw [roots_card (by omega),hs,Finset.card_insert_of_notMem hni]
          change _ = if RunPrefix G.w (l.val+1) c ∧ G.w y=c then
            q (l.val+1)*q (l.val+1)^(oppIn G.w c (l.val+2) y.val).card else 0
          rw [if_pos h,pow_succ]; ring
        · rw [mem_roots]; omega
        · rw [Finset.disjoint_left]
          intro x hx h'
          have hh:=mem_oppIn.mp hx
          rcases mem_insert.mp h' with rfl|hr
          · omega
          · exact hh.2.2 (h.1.2.2.1 _ hr)
      · have he : ∀ ω, ¬active G ω (.inr (.inl (l,c,j))) := by
          intro ω ha
          exact h ⟨ha.1,ha.2.1⟩
        have hp : prob d (fun ω=>active G ω (.inr (.inl (l,c,j))))=0 := by
          unfold prob
          have hh : (fun ω=>ind (active G ω (.inr (.inl (l,c,j)))))=(fun _=>0) := by
            funext ω; exact ind_false (he ω)
          rw [hh,exp_const]
        rw [hp]
        change 0=if RunPrefix G.w (l.val+1) c ∧ G.w y=c then _ else 0
        rw [if_neg h]
    · let y := dest m (.inr (.inr (l,k,c,j)):Contrib N)
      let L := l.val+1
      let J := L+(k.val+1)
      have hyv : y.val=J+1+j.val := dest_val hm _
      have hJ : J<m := by dsimp [J,L]; omega
      have hJval : (idx m J).val=J := idx_val hJ
      by_cases h : ReturnPrefix G.w L (k.val+1) c ∧ G.w y=c
      · have he : ∀ ω, active G ω (.inr (.inr (l,k,c,j))) ↔
            gainEvent G.keys (G.time ω) (roots m L) (interval m L J) (oppIn G.w c (J+1) y.val) (idx m J) y := by
          intro ω
          change (ReturnPrefix G.w L (k.val+1) c ∧ G.w y=c ∧ _) ↔ _
          simp [h.1,h.2,y,L,J]
        rw [prob_congr d he,gain_prob G.keys d G.time hrace _ _ _ _ _
          (root_nonempty (by dsimp [L]; omega) (by dsimp [L]; omega)) ?_ ?_ ?_ ?_ ?_]
        · rw [roots_card (by dsimp [L]; omega),interval_card (m:=m) (a:=L) (b:=J) (by dsimp [J]; omega) hJ.le]
          have he : J-L=k.val+1 := by dsimp [J]; omega
          rw [he]
          change _=if ReturnPrefix G.w L (k.val+1) c ∧ G.w y=c then
            p L^(k.val+1)*(q (L+1)^(oppIn G.w c (J+1) y.val).card - q L^(oppIn G.w c (J+1) y.val).card) else 0
          rw [if_pos h]
        · rw [mem_roots,hJval]; dsimp [J]; omega
        · rw [mem_roots]; dsimp [J] at hyv; omega
        · intro hn; have hh:=congrArg Fin.val hn; rw [hJval,hyv] at hh; omega
        · rw [Finset.disjoint_left]
          intro x ha hc
          have h1:=mem_interval.mp ha
          have h2:=mem_oppIn.mp hc
          omega
        · rw [Finset.disjoint_left]
          intro x hx hp
          have hi : L≤x.val ∧ x.val<y.val ∧ x.val≠J := by
            rcases mem_union.mp hx with ha|hc
            · have h1:=mem_interval.mp ha; omega
            · have h2:=mem_oppIn.mp hc; dsimp [J] at *; omega
          rcases mem_insert.mp hp with rfl|hp
          · exact hi.2.2 hJval
          · rcases mem_insert.mp hp with rfl|hp
            · omega
            · have := mem_roots.mp hp; omega
      · have he : ∀ ω, ¬active G ω (.inr (.inr (l,k,c,j))) := by
          intro ω ha
          exact h ⟨ha.1,ha.2.1⟩
        have hp : prob d (fun ω=>active G ω (.inr (.inr (l,k,c,j))))=0 := by
          unfold prob
          have hh : (fun ω=>ind (active G ω (.inr (.inr (l,k,c,j)))))=(fun _=>0) := by
            funext ω; exact ind_false (he ω)
          rw [hh,exp_const]
        rw [hp]
        change 0=if ReturnPrefix G.w L (k.val+1) c ∧ G.w y=c then _ else 0
        rw [if_neg h]

theorem local_mean_lower (G : LocalModel m E Ω) (d : Law Ω)
    (hrace : IndependentRaces d G.time) (hm : N+16≤m) :
    wordLower N G.w ≤ expectation d (fun ω=>(G.alive ω).card) := by
  have hh := exp_mono d (contribution_count G hm)
  rw [exp_sum] at hh
  unfold wordLower
  simp only [← contribution_probability G d hrace hm]
  exact hh

end ALS
