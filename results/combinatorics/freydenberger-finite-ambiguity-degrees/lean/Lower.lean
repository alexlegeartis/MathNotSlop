import Upper
namespace FA
open Letter

def shortSelector : Pair :=
  (⟨w0++u0,by decide⟩,⟨u0++v0++w0++v0++w0,by decide⟩)
def longSelector : Pair :=
  (⟨w0++u0++u0++v0++w0,by decide⟩,⟨v0++w0,by decide⟩)
def betaLeft : Pair := (⟨[c,a],by decide⟩,⟨[a,b,c,b,c],by decide⟩)
def betaRight : Pair := (⟨[c,a,a,b,c],by decide⟩,⟨[b,c],by decide⟩)
def T0 : Word := [c,a,a,b,c,a,b,c,a,a,b,c,b,c,a,b,c,a,b,c,b,c]
def betaShort : Pair := (⟨List.replicate 4 a++[b]++List.replicate 7 a,by decide⟩,
  ⟨T0,by decide⟩)

-- Exact kernel reductions for the terminal identities; no external string evaluation.
set_option maxRecDepth 10000 in
theorem witness_alpha : alpha shortSelector=alpha longSelector := by decide
theorem witness_left : beta betaLeft=T0 := by decide
theorem witness_right : beta betaRight=T0 := by decide
theorem witness_short : beta betaShort=D0++T0 := by decide
theorem witness_gap : x longSelector=x shortSelector++D0 := by decide
theorem witness_selectors_ne : shortSelector≠longSelector := by decide
theorem witness_leaves_ne : betaLeft≠betaRight := by decide
theorem witness_short_target : x shortSelector++beta betaShort=x longSelector++T0 := by
  rw [witness_short,witness_gap,List.append_assoc]

def chooseLeaf (b : Bool) : Pair := if b then betaLeft else betaRight

theorem chooseLeaf_beta (b : Bool) : beta (chooseLeaf b)=T0 := by
  cases b <;> simp [chooseLeaf,witness_left,witness_right]

theorem chooseLeaf_inj : Function.Injective chooseLeaf := by
  intro b b' h
  cases b <;> cases b' <;> simp_all [chooseLeaf,witness_leaves_ne,Ne.symm witness_leaves_ne]

/-- One all-short representation, and every binary choice on the long branch. -/
def witness (r : ℕ) : Option (Fin r→Bool) → Sub r
  | none => (shortSelector,fun _=>betaShort)
  | some bits => (longSelector,fun i=>chooseLeaf (bits i))

def target (r : ℕ) : Word :=
  pack a b r (alpha longSelector) (fun _=>x longSelector++T0)

theorem witness_output (r : ℕ) (b : Option (Fin r→Bool)) :
    out (witness r b)=target r := by
  cases b with
  | none =>
    change pack a b r (alpha shortSelector) (fun _=>x shortSelector++beta betaShort)=target r
    rw [witness_alpha,witness_short_target]; rfl
  | some bits =>
    change pack a b r (alpha longSelector) (fun i=>x longSelector++beta (chooseLeaf (bits i)))=target r
    simp_rw [chooseLeaf_beta]; rfl

theorem witness_injective (r : ℕ) : Function.Injective (witness r) := by
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some bits =>
      exact False.elim (witness_selectors_ne (congrArg Prod.fst h))
  | some p =>
    cases q with
    | none => exact False.elim (witness_selectors_ne (congrArg Prod.fst h.symm))
    | some q =>
      congr 1
      funext i
      exact chooseLeaf_inj (congrFun (congrArg Prod.snd h) i)

def witnessEmbedding (r : ℕ) : Option (Fin r→Bool) ↪ Rep r (target r) where
  toFun b := ⟨witness r b,witness_output r b⟩
  inj' p q h := witness_injective r (congrArg Subtype.val h)

theorem out_lower (r : ℕ) : Nonempty (Fin (2^r+1) ↪ Rep r (target r)) :=
  ⟨(codeEquiv r).symm.toEmbedding.trans (witnessEmbedding r)⟩

theorem out_exact (B : MSBound) (S : MSShape) (r : ℕ) : ExactlyDegree (out (r:=r)) (2^r+1) :=
  ⟨out_upper B S r, target r,out_lower r⟩

theorem literal_exact (B : MSBound) (S : MSShape) (r : ℕ) :
    ExactlyDegree (litEval (r:=r)) (2^r+1) := by
  refine ⟨fun t=>?_,target r,?_⟩
  · obtain ⟨e⟩ := out_upper B S r t
    exact ⟨(fibreEquiv r t).toEmbedding.trans e⟩
  · obtain ⟨e⟩ := out_lower r
    exact ⟨e.trans (fibreEquiv r (target r)).symm.toEmbedding⟩

end FA
