import Lean

namespace InverseDom
set_option maxRecDepth 10000
set_option maxHeartbeats 0

instance existsFinDecidable {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  if h : ∀ i, ¬ p i then
    isFalse (fun ⟨i, hi⟩ => h i hi)
  else
    isTrue (Classical.not_forall_not.mp h)

abbrev M8 := Fin 256
abbrev M3 := Fin 8
abbrev K := Fin 3
abbrev V := Fin 8
abbrev L := Fin 3

def nmask : Nat → Nat
 | 0 => 225 | 1 => 134 | 2 => 38 | 3 => 88
 | 4 => 184 | 5 => 53 | 6 => 73 | 7 => 147 | _ => 0

def color (v : V) : L :=
  if v.val == 0 || v.val == 4 then 0
  else if v.val == 5 || v.val == 7 then 2 else 1

abbrev mem8 (m : M8) (v : V) : Prop := m.val.testBit v.val = true
abbrev mem3 (m : M3) (l : L) : Prop := m.val.testBit l.val = true
abbrev hClosed (v w : V) : Prop := (nmask v.val).testBit w.val = true

def pop (n m : Nat) : Nat :=
  ((List.range n).filter fun i => m.testBit i).length

def cnt8 (m : M8) : Nat := pop 8 m.val
def cnt3 (m : M3) : Nat := pop 3 m.val

abbrev hCov (m : M8) (v : V) :=
  ∃ w : V, mem8 m w ∧ hClosed v w
abbrev hit (m : M8) (l : L) :=
  ∃ w : V, mem8 m w ∧ color w = l
abbrev hDom (u : M8) (d : M3) :=
  ∀ v : V, hCov u v ∨ mem3 d (color v)
abbrev dLocal (u : M8) (c : M3) :=
  ∀ l : L, mem3 c l ∨ hit u l
abbrev hInd (u : M8) :=
  ∀ v w : V, mem8 u v → mem8 u w → hClosed v w → v = w
abbrev fullColor (u : M8) (l : L) :=
  ∀ v : V, color v = l → hCov u v

def coveredColors (u : M8) : Nat :=
  ((List.range 3).filter fun l => decide (fullColor u (Fin.ofNat l))).length

-- Local certificates: finite, no axiom assumptions.
theorem closed_reflexive : ∀ v : V, hClosed v v := by native_decide
theorem closed_symmetric : ∀ v w : V, hClosed v w → hClosed w v := by native_decide
theorem hall : ∀ u : M8, coveredColors u ≤ cnt8 u := by native_decide
theorem hall_local : ∀ (u : M8) (d : M3), hDom u d → 3 ≤ cnt8 u + cnt3 d := by native_decide
theorem local_gamma : ∀ u : M8, hDom u 0 → 3 ≤ cnt8 u := by native_decide
theorem rainbow_gamma : ∀ u : M8, hDom u 0 → (∀ l : L, hit u l) → 4 ≤ cnt8 u := by native_decide
theorem inverse_local : ∀ (u : M8) (c : M3), hDom u 0 → dLocal u c → 4 ≤ cnt8 u + cnt3 c := by native_decide
theorem local_alpha : ∀ u : M8, hInd u → cnt8 u ≤ 3 := by native_decide
theorem gamma_witness : hDom 11 0 ∧ cnt8 11 = 3 := by native_decide
theorem rainbow_witness : ∃ u : M8, hDom u 0 ∧ (∀ l : L, hit u l) ∧ cnt8 u = 4 := by native_decide
theorem alpha_witness : hInd 42 ∧ cnt8 42 = 3 := by native_decide

theorem k_cases : ∀ i : K, i = 0 ∨ i = 1 ∨ i = 2 := by native_decide
theorem cnt8_zero : ∀ m : M8, cnt8 m = 0 → m = 0 := by native_decide
theorem cnt3_zero : ∀ m : M3, cnt3 m = 0 → m = 0 := by native_decide
theorem bit3_zero : ∀ l : L, ¬ mem3 0 l := by native_decide
theorem bit3_full : ∀ l : L, mem3 7 l := by native_decide
theorem all_bits3 : ∀ m : M3, (∀ l : L, mem3 m l) → m = 7 := by native_decide
theorem cnt3_7 : cnt3 7 = 3 := by native_decide
theorem exist_bit3 : ∀ m : M3, m ≠ 0 → ∃ l : L, mem3 m l := by native_decide
theorem one_mask : ∀ m : M3, (∀ l r : L, mem3 m l → mem3 m r → l = r) → cnt3 m ≤ 1 := by native_decide

-- The graph has 3*8+9+9 vertices. All subsets are represented by
-- one mask for each H copy and each of the two three-label slices.
inductive Vertex where
 | h (i : K) (v : V)
 | c (i : K) (l : L)
 | d (i : K) (l : L)
 deriving DecidableEq

structure State where
 u : K → M8
 c : K → M3
 d : K → M3

def mem (s : State) : Vertex → Prop
 | .h i v => mem8 (s.u i) v
 | .c i l => mem3 (s.c i) l
 | .d i l => mem3 (s.d i) l

-- Actual closed adjacency: the two label cliques, matched C-D edges,
-- and each D label is joined to its H colour.
def closed : Vertex → Vertex → Prop
 | .h i v, .h j w => i = j ∧ hClosed v w
 | .h i v, .d j l => i = j ∧ color v = l
 | .d i l, .h j v => i = j ∧ l = color v
 | .c _ _, .c _ _ => True
 | .d _ _, .d _ _ => True
 | .c i l, .d j m => i = j ∧ l = m
 | .d i l, .c j m => i = j ∧ l = m
 | _, _ => False

def Adj (x y : Vertex) : Prop := closed x y ∧ x ≠ y

def Dom (s : State) : Prop := ∀ v : Vertex, ∃ w : Vertex, mem s w ∧ closed v w
def Indep (s : State) : Prop :=
  ∀ v w : Vertex, mem s v → mem s w → closed v w → v = w

def sum8 (f : K → M8) : Nat := cnt8 (f 0) + cnt8 (f 1) + cnt8 (f 2)
def sum3 (f : K → M3) : Nat := cnt3 (f 0) + cnt3 (f 1) + cnt3 (f 2)
def size (s : State) : Nat := sum8 s.u + sum3 s.c + sum3 s.d

abbrev anyC (s : State) := ∃ (i : K) (l : L), mem3 (s.c i) l
abbrev anyD (s : State) := ∃ (i : K) (l : L), mem3 (s.d i) l

abbrev domFields (s : State) :=
 (∀ i : K, hDom (s.u i) (s.d i)) ∧
 (∀ (i : K) (l : L), anyC s ∨ mem3 (s.d i) l) ∧
 (∀ (i : K) (l : L), anyD s ∨ mem3 (s.c i) l ∨ hit (s.u i) l)

theorem dom_iff (s : State) : Dom s ↔ domFields s := by
 constructor
 · intro h
   refine ⟨?_, ?_, ?_⟩
   · intro i v
     obtain ⟨w, hw, hwc⟩ := h (.h i v)
     cases w with
     | h j w =>
       change i = j ∧ hClosed v w at hwc
       obtain ⟨rfl, hcl⟩ := hwc
       exact Or.inl ⟨w, hw, hcl⟩
     | c j l => exact False.elim hwc
     | d j l =>
       change i = j ∧ color v = l at hwc
       obtain ⟨rfl, he⟩ := hwc
       rw [he]
       exact Or.inr hw
   · intro i l
     obtain ⟨w, hw, hc⟩ := h (.c i l)
     cases w with
     | h j v => exact False.elim hc
     | c j m => exact Or.inl ⟨j, m, hw⟩
     | d j m =>
       change i = j ∧ l = m at hc
       obtain ⟨rfl, rfl⟩ := hc
       exact Or.inr hw
   · intro i l
     obtain ⟨w, hw, hc⟩ := h (.d i l)
     cases w with
     | h j v =>
       change i = j ∧ l = color v at hc
       obtain ⟨rfl, he⟩ := hc
       exact Or.inr (Or.inr ⟨v, hw, he.symm⟩)
     | c j m =>
       change i = j ∧ l = m at hc
       obtain ⟨rfl, rfl⟩ := hc
       exact Or.inr (Or.inl hw)
     | d j m => exact Or.inl ⟨j, m, hw⟩
 · intro h v
   cases v with
   | h i v =>
     rcases h.1 i v with ⟨w, hw, hcl⟩ | hd
     · exact ⟨.h i w, hw, ⟨rfl, hcl⟩⟩
     · exact ⟨.d i (color v), hd, ⟨rfl, rfl⟩⟩
   | c i l =>
     rcases h.2.1 i l with ⟨j, m, hc⟩ | hd
     · exact ⟨.c j m, hc, trivial⟩
     · exact ⟨.d i l, hd, ⟨rfl, rfl⟩⟩
   | d i l =>
     rcases h.2.2 i l with ⟨j, m, hd⟩ | hc | ⟨v, hv, he⟩
     · exact ⟨.d j m, hd, trivial⟩
     · exact ⟨.c i l, hc, ⟨rfl, rfl⟩⟩
     · exact ⟨.h i v, hv, ⟨rfl, he.symm⟩⟩

theorem sum3_zero (f : K → M3) (h : sum3 f = 0) : ∀ i : K, f i = 0 := by
 unfold sum3 at h
 intro i
 rcases k_cases i with h0 | h1 | h2
 · subst i; exact cnt3_zero _ (by omega)
 · subst i; exact cnt3_zero _ (by omega)
 · subst i; exact cnt3_zero _ (by omega)

theorem sum8_zero (f : K → M8) (h : sum8 f = 0) : ∀ i : K, f i = 0 := by
 unfold sum8 at h
 intro i
 rcases k_cases i with h0 | h1 | h2
 · subst i; exact cnt8_zero _ (by omega)
 · subst i; exact cnt8_zero _ (by omega)
 · subst i; exact cnt8_zero _ (by omega)

def D : State := ⟨fun _ => 0, fun _ => 0, fun _ => 7⟩

theorem D_size : size D = 9 := by native_decide
theorem D_dom : Dom D := (dom_iff D).mpr (by native_decide)

theorem min_dom (s : State) (h : Dom s) : 9 ≤ size s := by
 have hs := (dom_iff s).mp h
 have h0 := hall_local (s.u 0) (s.d 0) (hs.1 0)
 have h1 := hall_local (s.u 1) (s.d 1) (hs.1 1)
 have h2 := hall_local (s.u 2) (s.d 2) (hs.1 2)
 unfold size sum8 sum3
 omega

theorem unique_min (s : State) (h : Dom s) (hsize : size s ≤ 9) : s = D := by
 have hs := (dom_iff s).mp h
 have h0 := hall_local (s.u 0) (s.d 0) (hs.1 0)
 have h1 := hall_local (s.u 1) (s.d 1) (hs.1 1)
 have h2 := hall_local (s.u 2) (s.d 2) (hs.1 2)
 have hc : sum3 s.c = 0 := by
   unfold size sum8 sum3 at hsize
   unfold sum3
   omega
 have hC : ∀ i : K, s.c i = 0 := sum3_zero s.c hc
 have noC : ¬ anyC s := by
   intro he
   obtain ⟨i, l, hb⟩ := he
   rw [hC i] at hb
   exact bit3_zero l hb
 have hD : ∀ i : K, s.d i = 7 := by
   intro i
   apply all_bits3
   intro l
   exact (hs.2.1 i l).resolve_left noC
 have hd : sum3 s.d = 9 := by
   unfold sum3
   rw [hD 0, hD 1, hD 2, cnt3_7]
 have hu : sum8 s.u = 0 := by
   unfold size at hsize
   omega
 have hU : ∀ i : K, s.u i = 0 := sum8_zero s.u hu
 have hUf : s.u = fun _ => 0 := funext hU
 have hCf : s.c = fun _ => 0 := funext hC
 have hDf : s.d = fun _ => 7 := funext hD
 cases s with
 | mk u c d =>
   simp at hUf hCf hDf
   simp [D, hUf, hCf, hDf]

abbrev NoD (s : State) : Prop := ∀ i : K, s.d i = 0

theorem inverse_lower (s : State) (h : Dom s) (hn : NoD s) : 12 ≤ size s := by
 have hs := (dom_iff s).mp h
 have hH : ∀ i : K, hDom (s.u i) 0 := by
   intro i; simpa only [hn i] using hs.1 i
 have noD : ¬ anyD s := by
   intro he
   obtain ⟨i, l, hb⟩ := he
   rw [hn i] at hb
   exact bit3_zero l hb
 have hL : ∀ i : K, dLocal (s.u i) (s.c i) := by
   intro i l
   exact (hs.2.2 i l).resolve_left noD
 have h0 := inverse_local (s.u 0) (s.c 0) (hH 0) (hL 0)
 have h1 := inverse_local (s.u 1) (s.c 1) (hH 1) (hL 1)
 have h2 := inverse_local (s.u 2) (s.c 2) (hH 2) (hL 2)
 unfold size sum8 sum3
 omega

def T : State := ⟨fun _ => 11, fun _ => 4, fun _ => 0⟩
theorem T_size : size T = 12 := by native_decide
theorem T_dom : Dom T := (dom_iff T).mpr (by native_decide)
theorem T_noD : NoD T := by native_decide

-- Any independent set contains ≤3 vertices in each H-copy and at most
-- one each in the two label cliques.
abbrev cliqueInd (f : K → M3) :=
 ∀ (i j : K) (l r : L), mem3 (f i) l → mem3 (f j) r → i = j ∧ l = r

theorem clique_le_one (f : K → M3) (h : cliqueInd f) : sum3 f ≤ 1 := by
 have hm (i : K) : cnt3 (f i) ≤ 1 := by
   apply one_mask
   intro l r hl hr
   exact (h i i l r hl hr).2
 have hd (i j : K) (hne : i ≠ j) : f i = 0 ∨ f j = 0 := by
   by_cases hi : f i = 0
   · exact Or.inl hi
   by_cases hj : f j = 0
   · exact Or.inr hj
   obtain ⟨l, hl⟩ := exist_bit3 _ hi
   obtain ⟨r, hr⟩ := exist_bit3 _ hj
   exact False.elim (hne (h i j l r hl hr).1)
 have h01 := hd 0 1 (by decide)
 have h02 := hd 0 2 (by decide)
 have h12 := hd 1 2 (by decide)
 have hm0 := hm 0
 have hm1 := hm 1
 have hm2 := hm 2
 have hz : cnt3 0 = 0 := by decide
 unfold sum3
 rcases h01 with e0 | e1
 · rw [e0, hz]
   rcases h12 with e1 | e2
   · rw [e1, hz]; omega
   · rw [e2, hz]; omega
 · rw [e1, hz]
   rcases h02 with e0 | e2
   · rw [e0, hz]; omega
   · rw [e2, hz]; omega

abbrev indFields (s : State) :=
 (∀ i : K, hInd (s.u i)) ∧ cliqueInd s.c ∧ cliqueInd s.d ∧
 (∀ (i : K) (v : V) (l : L), mem8 (s.u i) v → mem3 (s.d i) l → color v ≠ l) ∧
 (∀ (i : K) (l : L), mem3 (s.c i) l → ¬ mem3 (s.d i) l)

theorem ind_iff (s : State) : Indep s ↔ indFields s := by
 constructor
 · intro h
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro i v w hv hw ha
     have e := h (.h i v) (.h i w) hv hw ⟨rfl, ha⟩
     cases e
     rfl
   · intro i j l r hl hr
     have e := h (.c i l) (.c j r) hl hr trivial
     cases e
     exact ⟨rfl, rfl⟩
   · intro i j l r hl hr
     have e := h (.d i l) (.d j r) hl hr trivial
     cases e
     exact ⟨rfl, rfl⟩
   · intro i v l hv hl he
     have e := h (.h i v) (.d i l) hv hl ⟨rfl, he⟩
     cases e
   · intro i l hc hd
     have e := h (.c i l) (.d i l) hc hd ⟨rfl, rfl⟩
     cases e
 · intro h v w hv hw ha
   cases v with
   | h i v =>
     cases w with
     | h j w =>
       change i = j ∧ hClosed v w at ha
       obtain ⟨rfl, hh⟩ := ha
       have e := h.1 i v w hv hw hh
       cases e; rfl
     | c j l => exact False.elim ha
     | d j l =>
       change i = j ∧ color v = l at ha
       obtain ⟨rfl, he⟩ := ha
       exact False.elim (h.2.2.2.1 i v l hv hw he)
   | c i l =>
     cases w with
     | h j v => exact False.elim ha
     | c j r =>
       obtain ⟨rfl, rfl⟩ := h.2.1 i j l r hv hw
       rfl
     | d j r =>
       change i = j ∧ l = r at ha
       obtain ⟨rfl, rfl⟩ := ha
       exact False.elim (h.2.2.2.2 i l hv hw)
   | d i l =>
     cases w with
     | h j v =>
       change i = j ∧ l = color v at ha
       obtain ⟨rfl, he⟩ := ha
       exact False.elim (h.2.2.2.1 i v l hw hv he.symm)
     | c j r =>
       change i = j ∧ l = r at ha
       obtain ⟨rfl, rfl⟩ := ha
       exact False.elim (h.2.2.2.2 i l hw hv)
     | d j r =>
       obtain ⟨rfl, rfl⟩ := h.2.2.1 i j l r hv hw
       rfl

theorem alpha_bound (s : State) (h : Indep s) : size s ≤ 11 := by
 have hf := (ind_iff s).mp h
 have h0 := local_alpha (s.u 0) (hf.1 0)
 have h1 := local_alpha (s.u 1) (hf.1 1)
 have h2 := local_alpha (s.u 2) (hf.1 2)
 have hc := clique_le_one s.c hf.2.1
 have hd := clique_le_one s.d hf.2.2.1
 unfold size sum8
 omega

def I : State := ⟨fun _ => 42, fun i => if i = 0 then 2 else 0,
 fun i => if i = 0 then 1 else 0⟩
theorem I_size : size I = 11 := by native_decide
theorem I_ind : Indep I := (ind_iff I).mpr (by native_decide)

-- A complete certified counterexample in the finite-mask graph model.
theorem exact_counterexample :
 Dom D ∧ size D = 9 ∧
 (∀ s : State, Dom s → 9 ≤ size s) ∧
 (∀ s : State, Dom s → size s ≤ 9 → s = D) ∧
 Dom T ∧ NoD T ∧ size T = 12 ∧
 (∀ s : State, Dom s → NoD s → 12 ≤ size s) ∧
 Indep I ∧ size I = 11 ∧
 (∀ s : State, Indep s → size s ≤ 11) :=
 ⟨D_dom,D_size,min_dom,unique_min,T_dom,T_noD,T_size,inverse_lower,I_ind,I_size,alpha_bound⟩

#print axioms exact_counterexample

-- The finite-mask representation covers every ordinary predicate on the
-- vertex constructors; this is not a restriction to special subsets.
def pack8 (a b c d e f g h : Bool) : M8 :=
  Fin.ofNat (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat +
             16*e.toNat + 32*f.toNat + 64*g.toNat + 128*h.toNat)
def pack3 (a b c : Bool) : M3 :=
  Fin.ofNat (a.toNat + 2*b.toNat + 4*c.toNat)

theorem pack8_check : ∀ a b c d e f g h : Bool,
  (mem8 (pack8 a b c d e f g h) 0 ↔ a = true) ∧
  (mem8 (pack8 a b c d e f g h) 1 ↔ b = true) ∧
  (mem8 (pack8 a b c d e f g h) 2 ↔ c = true) ∧
  (mem8 (pack8 a b c d e f g h) 3 ↔ d = true) ∧
  (mem8 (pack8 a b c d e f g h) 4 ↔ e = true) ∧
  (mem8 (pack8 a b c d e f g h) 5 ↔ f = true) ∧
  (mem8 (pack8 a b c d e f g h) 6 ↔ g = true) ∧
  (mem8 (pack8 a b c d e f g h) 7 ↔ h = true) := by native_decide

theorem pack3_check : ∀ a b c : Bool,
  (mem3 (pack3 a b c) 0 ↔ a = true) ∧
  (mem3 (pack3 a b c) 1 ↔ b = true) ∧
  (mem3 (pack3 a b c) 2 ↔ c = true) := by native_decide

theorem v_cases : ∀ v : V,
  v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by native_decide

def pack8f (f : V → Bool) : M8 := pack8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
def pack3f (f : L → Bool) : M3 := pack3 (f 0) (f 1) (f 2)

theorem pack8f_check (f : V → Bool) (v : V) : mem8 (pack8f f) v ↔ f v = true := by
 have hp := pack8_check (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
 rcases v_cases v with h | h | h | h | h | h | h | h
 · subst v; exact hp.1
 · subst v; exact hp.2.1
 · subst v; exact hp.2.2.1
 · subst v; exact hp.2.2.2.1
 · subst v; exact hp.2.2.2.2.1
 · subst v; exact hp.2.2.2.2.2.1
 · subst v; exact hp.2.2.2.2.2.2.1
 · subst v; exact hp.2.2.2.2.2.2.2

theorem pack3f_check (f : L → Bool) (l : L) : mem3 (pack3f f) l ↔ f l = true := by
 have hp := pack3_check (f 0) (f 1) (f 2)
 rcases k_cases l with h | h | h
 · subst l; exact hp.1
 · subst l; exact hp.2.1
 · subst l; exact hp.2.2

noncomputable def encode (S : Vertex → Prop) : State := by
 letI : ∀ p : Prop, Decidable p := Classical.propDecidable
 exact ⟨fun i => pack8f (fun v => decide (S (.h i v))),
        fun i => pack3f (fun l => decide (S (.c i l))),
        fun i => pack3f (fun l => decide (S (.d i l)))⟩

theorem encode_member (S : Vertex → Prop) (v : Vertex) : mem (encode S) v ↔ S v := by
 letI : ∀ p : Prop, Decidable p := Classical.propDecidable
 cases v with
 | h i v =>
   change mem8 (pack8f (fun w => decide (S (.h i w)))) v ↔ S (.h i v)
   rw [pack8f_check]; exact Iff.of_eq decide_eq_true_eq
 | c i l =>
   change mem3 (pack3f (fun j => decide (S (.c i j)))) l ↔ S (.c i l)
   rw [pack3f_check]; exact Iff.of_eq decide_eq_true_eq
 | d i l =>
   change mem3 (pack3f (fun j => decide (S (.d i j)))) l ↔ S (.d i l)
   rw [pack3f_check]; exact Iff.of_eq decide_eq_true_eq

theorem mask8_ext : ∀ u v : M8, (∀ x : V, mem8 u x ↔ mem8 v x) → u = v := by native_decide
theorem mask3_ext : ∀ u v : M3, (∀ x : L, mem3 u x ↔ mem3 v x) → u = v := by native_decide

theorem state_ext (s t : State) (h : ∀ v : Vertex, mem s v ↔ mem t v) : s = t := by
 have hu : s.u = t.u := funext (fun i => mask8_ext _ _ (fun v => h (.h i v)))
 have hc : s.c = t.c := funext (fun i => mask3_ext _ _ (fun v => h (.c i v)))
 have hd : s.d = t.d := funext (fun i => mask3_ext _ _ (fun v => h (.d i v)))
 cases s with
 | mk u c d =>
   cases t with
   | mk u' c' d' =>
     simp at hu hc hd
     simp [hu, hc, hd]

theorem encode_inverse (s : State) : encode (mem s) = s :=
  state_ext _ _ (encode_member (mem s))

-- Validate the actual simple graph and its 42-point enumeration.
theorem graph_closed_reflexive (v : Vertex) : closed v v := by
 cases v with
 | h i v => exact ⟨rfl, closed_reflexive v⟩
 | c i l => trivial
 | d i l => trivial

theorem graph_closed_symmetric (x y : Vertex) (h : closed x y) : closed y x := by
 cases x <;> cases y <;> simp only [closed] at h ⊢
 all_goals try exact h
 all_goals try exact ⟨h.1.symm, h.2.symm⟩
 exact ⟨h.1.symm, closed_symmetric _ _ h.2⟩

theorem graph_simple (x : Vertex) : ¬ Adj x x := by
 intro h
 exact h.2 rfl

theorem graph_adj_symmetric (x y : Vertex) (h : Adj x y) : Adj y x :=
  ⟨graph_closed_symmetric x y h.1, fun e => h.2 e.symm⟩

def vertexAt (v : Fin 42) : Vertex :=
  if v.val < 24 then .h (Fin.ofNat (v.val / 8)) (Fin.ofNat (v.val % 8))
  else if v.val < 33 then .c (Fin.ofNat ((v.val-24)/3)) (Fin.ofNat ((v.val-24)%3))
  else .d (Fin.ofNat ((v.val-33)/3)) (Fin.ofNat ((v.val-33)%3))

theorem vertexAt_inj : ∀ i j : Fin 42, vertexAt i = vertexAt j → i = j := by native_decide
theorem vertexAt_h : ∀ i : K, ∀ v : V, ∃ j : Fin 42, vertexAt j = .h i v := by native_decide
theorem vertexAt_c : ∀ i : K, ∀ l : L, ∃ j : Fin 42, vertexAt j = .c i l := by native_decide
theorem vertexAt_d : ∀ i : K, ∀ l : L, ∃ j : Fin 42, vertexAt j = .d i l := by native_decide
theorem vertexAt_surj (v : Vertex) : ∃ j : Fin 42, vertexAt j = v := by
 cases v with
 | h i v => exact vertexAt_h i v
 | c i l => exact vertexAt_c i l
 | d i l => exact vertexAt_d i l

-- Cardinality is the number of selected vertices in the nine disjoint
-- coordinate blocks. These blocks constitute all 42 vertices.
noncomputable def card (S : Vertex → Prop) : Nat := size (encode S)
theorem card_state (s : State) : card (mem s) = size s := by
 unfold card
 rw [encode_inverse]

def predDom (S : Vertex → Prop) : Prop := ∀ v, ∃ w, S w ∧ closed v w
def predInd (S : Vertex → Prop) : Prop :=
  ∀ v w, S v → S w → closed v w → v = w
def predNoD (S : Vertex → Prop) : Prop := ∀ (i : K) (l : L), ¬ S (.d i l)

theorem dom_encode (S : Vertex → Prop) : predDom S ↔ Dom (encode S) := by
 constructor <;> intro h v
 · obtain ⟨w, hw, hc⟩ := h v
   exact ⟨w, (encode_member S w).mpr hw, hc⟩
 · obtain ⟨w, hw, hc⟩ := h v
   exact ⟨w, (encode_member S w).mp hw, hc⟩

theorem ind_encode (S : Vertex → Prop) : predInd S ↔ Indep (encode S) := by
 constructor <;> intro h v w hv hw hc
 · exact h v w ((encode_member S v).mp hv) ((encode_member S w).mp hw) hc
 · exact h v w ((encode_member S v).mpr hv) ((encode_member S w).mpr hw) hc

theorem noD_encode (S : Vertex → Prop) : predNoD S ↔ NoD (encode S) := by
 constructor
 · intro h i
   by_cases hn : (encode S).d i = 0
   · exact hn
   · obtain ⟨l, hl⟩ := exist_bit3 _ hn
     exact False.elim (h i l ((encode_member S (.d i l)).mp hl))
 · intro h i l hs
   have hm := (encode_member S (.d i l)).mpr hs
   change mem3 ((encode S).d i) l at hm
   rw [h i] at hm
   exact bit3_zero l hm

theorem predicate_counterexample :
 predDom (mem D) ∧ card (mem D) = 9 ∧
 (∀ S : Vertex → Prop, predDom S → 9 ≤ card S) ∧
 (∀ S : Vertex → Prop, predDom S → card S ≤ 9 → ∀ v, S v ↔ mem D v) ∧
 predDom (mem T) ∧ predNoD (mem T) ∧ card (mem T) = 12 ∧
 (∀ S : Vertex → Prop, predDom S → predNoD S → 12 ≤ card S) ∧
 predInd (mem I) ∧ card (mem I) = 11 ∧
 (∀ S : Vertex → Prop, predInd S → card S ≤ 11) := by
 refine ⟨D_dom, ?_, ?_, ?_, T_dom, ?_, ?_, ?_, I_ind, ?_, ?_⟩
 · rw [card_state]; exact D_size
 · intro S hs
   exact min_dom _ ((dom_encode S).mp hs)
 · intro S hs hcard v
   have he := unique_min (encode S) ((dom_encode S).mp hs) hcard
   exact (encode_member S v).symm.trans (by rw [he])
 · apply (noD_encode _).mpr
   rw [encode_inverse]; exact T_noD
 · rw [card_state]; exact T_size
 · intro S hs hn
   exact inverse_lower _ ((dom_encode S).mp hs) ((noD_encode S).mp hn)
 · rw [card_state]; exact I_size
 · intro S hs
   exact alpha_bound _ ((ind_encode S).mp hs)

#print axioms predicate_counterexample

-- Exact graph cardinality bridge, with no global enumeration of subsets.
def selBool (s : State) : Vertex → Bool
 | .h i v => (s.u i).val.testBit v.val
 | .c i l => (s.c i).val.testBit l.val
 | .d i l => (s.d i).val.testBit l.val

theorem selBool_iff (s : State) (v : Vertex) : selBool s v = true ↔ mem s v := by
 cases v <;> rfl

def hIndices (i : K) : List Nat := (List.range 8).map (fun v => 8*i.val+v)
def cIndices (i : K) : List Nat := (List.range 3).map (fun l => 24+3*i.val+l)
def dIndices (i : K) : List Nat := (List.range 3).map (fun l => 33+3*i.val+l)

theorem index_partition :
 List.range 42 = hIndices 0 ++ hIndices 1 ++ hIndices 2 ++
   cIndices 0 ++ cIndices 1 ++ cIndices 2 ++ dIndices 0 ++ dIndices 1 ++ dIndices 2 := by decide

def countOn (s : State) (l : List Nat) : Nat :=
  (l.filter fun j => selBool s (vertexAt (Fin.ofNat j))).length

theorem filter_append' (p : α → Bool) (xs ys : List α) :
 (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
   simp only [List.cons_append, List.filter_cons, ih]
   cases h : p a <;> rfl

theorem countOn_append (s : State) (xs ys : List Nat) :
 countOn s (xs ++ ys) = countOn s xs + countOn s ys := by
 unfold countOn
 rw [filter_append', List.length_append]

theorem h_count_const : ∀ (m : M8) (i : K),
 countOn ⟨fun _ => m, fun _ => 0, fun _ => 0⟩ (hIndices i) = cnt8 m := by native_decide
theorem c_count_const : ∀ (m : M3) (i : K),
 countOn ⟨fun _ => 0, fun _ => m, fun _ => 0⟩ (cIndices i) = cnt3 m := by native_decide
theorem d_count_const : ∀ (m : M3) (i : K),
 countOn ⟨fun _ => 0, fun _ => 0, fun _ => m⟩ (dIndices i) = cnt3 m := by native_decide

theorem h_count (s : State) (i : K) : countOn s (hIndices i) = cnt8 (s.u i) := by
 rcases k_cases i with h | h | h
 · subst i; exact h_count_const (s.u 0) 0
 · subst i; exact h_count_const (s.u 1) 1
 · subst i; exact h_count_const (s.u 2) 2

theorem c_count (s : State) (i : K) : countOn s (cIndices i) = cnt3 (s.c i) := by
 rcases k_cases i with h | h | h
 · subst i; exact c_count_const (s.c 0) 0
 · subst i; exact c_count_const (s.c 1) 1
 · subst i; exact c_count_const (s.c 2) 2

theorem d_count (s : State) (i : K) : countOn s (dIndices i) = cnt3 (s.d i) := by
 rcases k_cases i with h | h | h
 · subst i; exact d_count_const (s.d 0) 0
 · subst i; exact d_count_const (s.d 1) 1
 · subst i; exact d_count_const (s.d 2) 2

theorem state_card_count (s : State) : size s = countOn s (List.range 42) := by
 rw [index_partition]
 repeat rw [countOn_append]
 simp only [h_count, c_count, d_count, size, sum8, sum3]
 omega

noncomputable def predicateCount (S : Vertex → Prop) : Nat := by
 letI : ∀ p : Prop, Decidable p := Classical.propDecidable
 exact ((List.range 42).filter fun j => decide (S (vertexAt (Fin.ofNat j)))).length

theorem card_eq_vertexCount (S : Vertex → Prop) : card S = predicateCount S := by
 letI : ∀ p : Prop, Decidable p := Classical.propDecidable
 unfold card predicateCount
 rw [state_card_count]
 unfold countOn
 have eh : (fun j : Nat => selBool (encode S) (vertexAt (Fin.ofNat j))) =
     (fun j : Nat => decide (S (vertexAt (Fin.ofNat j)))) := by
   funext j
   have h := (selBool_iff (encode S) (vertexAt (Fin.ofNat j))).trans
     (encode_member S (vertexAt (Fin.ofNat j)))
   by_cases hh : S (vertexAt (Fin.ofNat j))
   · have h' := h.mpr hh
     rw [h', decide_eq_true hh]
   · have h' : selBool (encode S) (vertexAt (Fin.ofNat j)) = false := by
       cases he : selBool (encode S) (vertexAt (Fin.ofNat j)) with
       | false => rfl
       | true => exact False.elim (hh (h.mp he))
     rw [h', decide_eq_false hh]
 rw [eh]

theorem graph_no_isolates (v : Vertex) : ∃ w, Adj v w := by
 cases v with
 | h i x => exact ⟨.d i (color x), ⟨rfl,rfl⟩, by intro h; cases h⟩
 | c i l => exact ⟨.d i l, ⟨rfl,rfl⟩, by intro h; cases h⟩
 | d i l => exact ⟨.c i l, ⟨rfl,rfl⟩, by intro h; cases h⟩

#print axioms predicate_counterexample
#print axioms card_eq_vertexCount
#print axioms graph_no_isolates

abbrev DisjointPred (S R : Vertex → Prop) := ∀ v, S v → ¬ R v

theorem bit8_zero : ∀ v : V, ¬ mem8 0 v := by native_decide

theorem noD_disjoint (S : Vertex → Prop) : predNoD S ↔ DisjointPred S (mem D) := by
 constructor
 · intro h v hv hd
   cases v with
   | h i x => exact bit8_zero x hd
   | c i l => exact bit3_zero l hd
   | d i l => exact h i l hv
 · intro h i l hs
   exact h (.d i l) hs (bit3_full l)

-- The graph is connected, in addition to being simple and isolate-free.
inductive Walk : Vertex → Vertex → Prop where
 | refl (v : Vertex) : Walk v v
 | step {u v w : Vertex} : Adj u v → Walk v w → Walk u w

theorem walk_append {u v w : Vertex} (h : Walk u v) (g : Walk v w) : Walk u w := by
 induction h with
 | refl x => exact g
 | step ha hp ih => exact Walk.step ha (ih g)

theorem walk_reverse {u v : Vertex} (h : Walk u v) : Walk v u := by
 induction h with
 | refl x => exact Walk.refl x
 | step ha hp ih =>
   exact walk_append ih (Walk.step (graph_adj_symmetric _ _ ha) (Walk.refl _))

def hub : Vertex := .c 0 0
theorem c_to_hub (i : K) (l : L) : Walk (.c i l) hub := by
 by_cases h : Vertex.c i l = hub
 · rw [h]; exact Walk.refl hub
 · exact Walk.step (v := hub) ⟨trivial,h⟩ (Walk.refl hub)

theorem graph_to_hub (v : Vertex) : Walk v hub := by
 cases v with
 | c i l => exact c_to_hub i l
 | d i l => exact Walk.step (v := Vertex.c i l) ⟨⟨rfl,rfl⟩, by intro h; cases h⟩ (c_to_hub i l)
 | h i x =>
   exact Walk.step (v := Vertex.d i (color x)) ⟨⟨rfl,rfl⟩, by intro h; cases h⟩
      (Walk.step (v := Vertex.c i (color x)) ⟨⟨rfl,rfl⟩, by intro h; cases h⟩ (c_to_hub i (color x)))

theorem graph_connected (x y : Vertex) : Walk x y :=
  walk_append (graph_to_hub x) (walk_reverse (graph_to_hub y))

-- Fully quantified ordinary graph form. The counts here are literally the
-- lengths of the selected elements of a bijective 42-point enumeration.
theorem ordinary_counterexample :
 (∀ x : Vertex, ¬ Adj x x) ∧
 (∀ x y : Vertex, Adj x y → Adj y x) ∧
 (∀ x : Vertex, ∃ y, Adj x y) ∧
 (∀ x y : Vertex, Walk x y) ∧
 predDom (mem D) ∧ predicateCount (mem D) = 9 ∧
 (∀ S : Vertex → Prop, predDom S → 9 ≤ predicateCount S) ∧
 (∀ S : Vertex → Prop, predDom S → predicateCount S ≤ 9 → ∀ v, S v ↔ mem D v) ∧
 predDom (mem T) ∧ DisjointPred (mem T) (mem D) ∧ predicateCount (mem T) = 12 ∧
 (∀ S : Vertex → Prop, predDom S → DisjointPred S (mem D) → 12 ≤ predicateCount S) ∧
 predInd (mem I) ∧ predicateCount (mem I) = 11 ∧
 (∀ S : Vertex → Prop, predInd S → predicateCount S ≤ 11) := by
 have hp := predicate_counterexample
 refine ⟨graph_simple, graph_adj_symmetric, graph_no_isolates, graph_connected,
   hp.1, ?_, ?_, ?_, hp.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · rw [← card_eq_vertexCount]; exact hp.2.1
 · intro S hs
   rw [← card_eq_vertexCount]
   exact hp.2.2.1 S hs
 · intro S hs hc
   rw [← card_eq_vertexCount] at hc
   exact hp.2.2.2.1 S hs hc
 · exact (noD_disjoint _).mp hp.2.2.2.2.2.1
 · rw [← card_eq_vertexCount]; exact hp.2.2.2.2.2.2.1
 · intro S hs hd
   rw [← card_eq_vertexCount]
   exact hp.2.2.2.2.2.2.2.1 S hs ((noD_disjoint S).mpr hd)
 · exact hp.2.2.2.2.2.2.2.2.1
 · rw [← card_eq_vertexCount]; exact hp.2.2.2.2.2.2.2.2.2.1
 · intro S hs
   rw [← card_eq_vertexCount]
   exact hp.2.2.2.2.2.2.2.2.2.2 S hs

#print axioms ordinary_counterexample
end InverseDom
