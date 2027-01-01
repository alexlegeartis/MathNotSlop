import Transfer
namespace Poz
noncomputable section
local instance propDecClass (p:Prop) : Decidable p := Classical.propDecidable p
variable {A:Type*} [DecidableEq A]

/-- The source equivalence of ending scenarios: equal lengths, identical
P-copy positions and, under §7, identical matching suffix-prefix lengths.
The latter is equivalent to identical longest suffix-prefix. -/
def Model.equivalent (m:Model A) (r:Bool) (u v:List A) : Prop :=
  u.length=v.length ∧ (∀ a, At m.P u a ↔ At m.P v a) ∧
  (r=true → ∀ k, k≤m.P.length → k≤u.length →
    (At (m.P.take k) u (u.length-k) ↔ At (m.P.take k) v (v.length-k)))

lemma equivalent_symm {m:Model A} {r:Bool} {u v:List A} (h:m.equivalent r u v) : m.equivalent r v u := by
  refine ⟨h.1.symm,fun a=>(h.2.1 a).symm,?_⟩
  intro hr k hk hkv
  exact (h.2.2 hr k hk (h.1.symm ▸ hkv)).symm

lemma equivalent_mark {m:Model A} {r:Bool} {u v:List A} (h:m.equivalent r u v) {i:ℕ}
    (hm:m.mark r u i) : m.mark r v i := by
  have hl:=h.1
  rcases hm with ⟨a,ha,h₁,h₂⟩|hs|⟨hr,k,hk,hku,hq,hi⟩
  · exact Or.inl ⟨a,(h.2.1 a).mp ha,h₁,h₂⟩
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr ⟨hr,k,hk,by omega,(h.2.2 hr k hk hku).mp hq,by omega⟩)

lemma equivalent_letter {m:Model A} {r:Bool} {u v:List A} (hu:m.motif u) (hv:m.motif v)
    (h:m.equivalent r u v) {i:ℕ} (hi:i<u.length) (hm:m.mark r u i) : u[i]?=v[i]? := by
  have hl:=h.1
  rcases hm with ⟨a,ha,h₁,h₂⟩|hs|⟨hr,k,hk,hku,hq,hik⟩
  · have hb:=(h.2.1 a).mp ha
    have H:=ha.2 (i-a) (by omega)
    have G:=hb.2 (i-a) (by omega)
    rw [show a+(i-a)=i by omega] at H G
    exact H.trans G.symm
  · have hsu:=motif_S_le hu
    have hsv:=motif_S_le hv
    let a:=u.length-m.S.length
    have j:i-a<m.S.length:=by dsimp [a]; omega
    have H:=hu.2.2.2.2 (i-a) j
    have G:=hv.2.2.2.2 (i-a) j
    have e:u.length-m.S.length+(i-a)=i:=by dsimp [a]; omega
    have e':v.length-m.S.length+(i-a)=i:=by dsimp [a]; omega
    rw [e] at H; rw [e'] at G
    exact H.trans G.symm
  · have hq':=(h.2.2 hr k hk hku).mp hq
    have len:(m.P.take k).length=k:=List.length_take_of_le hk
    let a:=u.length-k
    have j:i-a<(m.P.take k).length:=by rw [len]; dsimp [a]; omega
    have H:=hq.2 (i-a) j
    have G:=hq'.2 (i-a) j
    have e:u.length-k+(i-a)=i:=by dsimp [a]; omega
    have e':v.length-k+(i-a)=i:=by dsimp [a]; omega
    rw [e] at H; rw [e'] at G
    exact H.trans G.symm

lemma template_eq_of_equivalent {m:Model A} {r:Bool} {u v:List A} (hu:m.motif u) (hv:m.motif v)
    (h:m.equivalent r u v) : m.template r u=m.template r v := by
  have hl:=h.1
  apply List.ext_getElem?
  intro i
  by_cases hi:i<u.length
  · rw [template_get m r u hi,template_get m r v (by omega)]
    by_cases hm:m.mark r u i
    · rw [if_pos hm,if_pos (equivalent_mark h hm),equivalent_letter hu hv h hi hm]
    · have hmv:¬m.mark r v i:=fun h'=>hm (equivalent_mark (equivalent_symm h) h')
      rw [if_neg hm,if_neg hmv]
  · rw [List.getElem?_eq_none (by rw [template_length]; omega),
      List.getElem?_eq_none (by rw [template_length]; omega)]

lemma pcopy_transfer {m:Model A} {r:Bool} {u v:List A} (h:m.template r u=m.template r v)
    {a:ℕ} (ha:At m.P u a) : At m.P v a := by
  have hl:=congrArg List.length h
  simp only [template_length] at hl
  have H := template_fits_self m r v
  rw [←h] at H
  have hp:=ha.1
  have H' := transfer_P H ha (le_refl m.P.length) (by omega)
  rwa [List.take_length] at H'

lemma suffix_transfer {m:Model A} {u v:List A} (h:m.template true u=m.template true v)
    {k:ℕ} (hk:k≤m.P.length) (hku:k≤u.length) (ha:At (m.P.take k) u (u.length-k)) :
    At (m.P.take k) v (v.length-k) := by
  have hl:=congrArg List.length h
  simp only [template_length] at hl
  have H:=template_fits_self m true v
  rw [←h] at H
  have hlen:(m.P.take k).length=k:=List.length_take_of_le hk
  have H' := transfer_prefix H ha (le_refl (m.P.take k).length) (by omega)
    (fun j hj => Or.inr (Or.inr ⟨rfl,k,hk,hku,ha,by omega⟩))
  rw [List.take_length,hl] at H'
  exact H'

theorem template_eq_iff_source {m:Model A} {r:Bool} {u v:List A} (hu:m.motif u) (hv:m.motif v) :
    m.template r u=m.template r v ↔ m.equivalent r u v := by
  constructor
  · intro h
    have hl:=congrArg List.length h; simp only [template_length] at hl
    refine ⟨hl,fun a=>⟨pcopy_transfer h,pcopy_transfer h.symm⟩,?_⟩
    intro hr k hk hku
    subst r
    exact ⟨suffix_transfer h hk hku,suffix_transfer h.symm hk (by omega)⟩
  · exact template_eq_of_equivalent hu hv

end
end Poz
