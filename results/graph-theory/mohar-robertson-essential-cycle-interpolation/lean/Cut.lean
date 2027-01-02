import Circle
namespace Interp
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E}
def sideSpan (G : Graph V E) (U : Finset V) : Submodule K (Cyc G) :=
  Submodule.span K {z | ∃ C : Circle G, C.sites ⊆ U ∧ z = C.cyc}

lemma fromSide (F : Pairing (Cyc G)) (U : Finset V)
    (h : ¬ sideSpan G U ≤ LinearMap.ker F) :
    ∃ C : Circle G, C.sites ⊆ U ∧ F C.cyc ≠ 0 := by
  by_contra! hn
  apply h
  apply Submodule.span_le.mpr
  rintro z ⟨C,hC,rfl⟩
  exact LinearMap.mem_ker.mpr (hn C hC)

theorem twoCircles (F : Pairing (Cyc G)) (essential : Circle G → Prop)

    (cut : ∀ C : Circle G, essential C → F C.cyc = 0 →
      ∃ U W : Finset V, (¬ sideSpan G U ≤ LinearMap.ker F) ∧
        (¬ sideSpan G W ≤ LinearMap.ker F) ∧
        ∀ D : Circle G, Disjoint C.sites D.sites →
          Disjoint U D.sites ∨ Disjoint W D.sites)
    (A B : Circle G) (ha : essential A) (hb : essential B) (hd : Disjoint A.sites B.sites) :
    ∃ X Y : Circle G, Disjoint X.sites Y.sites ∧ F X.cyc ≠ 0 ∧ F Y.cyc ≠ 0 := by
  have step (C D : Circle G) (hc : essential C) (h : Disjoint C.sites D.sites) :
      ∃ X : Circle G, Disjoint X.sites D.sites ∧ F X.cyc ≠ 0 := by
    by_cases e : F C.cyc = 0
    · obtain ⟨U,W,hu,hw,sep⟩ := cut C hc e
      rcases sep D h with l|r
      · obtain ⟨X,hx,ex⟩ := fromSide F U hu
        exact ⟨X,Disjoint.mono_left hx l,ex⟩
      · obtain ⟨X,hx,ex⟩ := fromSide F W hw
        exact ⟨X,Disjoint.mono_left hx r,ex⟩
    exact ⟨C,h,e⟩
  obtain ⟨X,hx,ex⟩ := step A B ha hd
  obtain ⟨Y,hy,ey⟩ := step B X hb hx.symm
  exact ⟨X,Y,hy.symm,ex,ey⟩
end Interp
