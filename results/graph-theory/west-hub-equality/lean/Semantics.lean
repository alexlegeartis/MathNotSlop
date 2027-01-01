module
public import Minimum

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem reach_induced {S : Finset V} {x y : V} (hx : x∈S) (hy : y∈S) :
    Reach G S x y ↔ (G.induce (↑S : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .rfl
    | @tail b c h hc e ih =>
      exact (ih h.finish).trans (SimpleGraph.Adj.reachable (show
        (G.induce (↑S : Set V)).Adj ⟨b,h.finish⟩ ⟨c,hc⟩ from e))
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    generalize heqx : (⟨x,hx⟩ : (↑S : Set V)) = a at h
    generalize heqy : (⟨y,hy⟩ : (↑S : Set V)) = b at h
    have hh : ∀ a b : (↑S : Set V),
        Relation.ReflTransGen (G.induce (↑S : Set V)).Adj a b→Reach G S a.val b.val := by
      intro a b hab
      induction hab with
      | refl => exact .refl a.property
      | @tail b c h e ih => exact .tail ih c.property e
    simpa [←heqx,←heqy] using hh a b h

theorem conn_induced {S : Finset V} : Conn G S ↔ (G.induce (↑S : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨⟨r,hr⟩,h⟩
    exact ⟨fun x y=>(reach_induced x.property y.property).mp (h x.val x.property y.val y.property),⟨⟨r,hr⟩⟩⟩
  · rintro ⟨h,⟨r⟩⟩
    exact ⟨⟨r.val,r.property⟩,fun x hx y hy => (reach_induced hx hy).mpr (h ⟨x,hx⟩ ⟨y,hy⟩)⟩

theorem reach_walk {S : Finset V} {x y : V} (h : Reach G S x y) :
    ∃ p : G.Walk x y, ∀ z∈p.support, z∈S := by
  induction h with
  | refl hx => exact ⟨.nil,by simp [hx]⟩
  | tail h hw e ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.append e.toWalk,?_⟩
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz|hz
    · exact hp z hz
    · simp [SimpleGraph.Adj.toWalk] at hz
      rcases hz with rfl|rfl
      · exact h.finish
      · exact hw

/-- Literal source wording using actual simple paths and their internal vertices. -/
def PathHub (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∉S, ∀ y∉S, ∃ p : G.Walk x y, p.IsPath ∧
    ∀ z∈p.support, z≠x → z≠y → z∈S

theorem hub_to_pathHub {S : Finset V} (h : Hub G S) : PathHub G S := by
  classical
  intro x hx y hy
  rcases h x hx y hy with he | e | ⟨a,ha,b,hb,ea,hr,eb⟩
  · subst y
    refine ⟨.nil,by simp,?_⟩
    intro z hz hne _
    simp at hz
    exact False.elim (hne hz)
  · refine ⟨e.toWalk,by simp [e.ne],?_⟩
    intro z hz hnx hny
    simp [SimpleGraph.Adj.toWalk] at hz
    exact False.elim (hz.elim hnx hny)
  · obtain ⟨q,hq⟩ := reach_walk hr
    let p : G.Walk x y := ea.toWalk.append (q.append eb.symm.toWalk)
    refine ⟨p.toPath,p.toPath.isPath,?_⟩
    intro z hz hnx hny
    have hzp := p.support_toPath_subset_support hz
    simp only [p,SimpleGraph.Walk.mem_support_append_iff] at hzp
    rcases hzp with hz | hz | hz
    · simp [SimpleGraph.Adj.toWalk] at hz
      rcases hz with he|he
      · exact False.elim (hnx he)
      · exact he.symm ▸ ha
    · exact hq _ hz
    · simp [SimpleGraph.Adj.toWalk] at hz
      rcases hz with he|he
      · exact he.symm ▸ hb
      · exact False.elim (hny he)

/-- From an internal starting vertex, a walk ending outside yields a last
internal neighbor, provided all other support vertices are internal. -/
theorem tail_exit {S : Finset V} {a y : V} (q : G.Walk a y)
    (ha : a∈S) (hy : y∉S)
    (hq : ∀ z∈q.support, z≠y→z∈S) :
    ∃ b∈S, Reach G S a b ∧ G.Adj y b := by
  induction q with
  | nil => contradiction
  | @cons u v w e q ih =>
    by_cases h : v=w
    · subst v
      exact ⟨u,ha,.refl ha,e.symm⟩
    · have hv : v∈S := hq v (by simp [SimpleGraph.Walk.support_cons, q.start_mem_support]) h
      have hq' : ∀ z∈q.support, z≠w→z∈S :=
        fun z hz hn=>hq z (by simp [SimpleGraph.Walk.support_cons,hz]) hn
      obtain ⟨b,hb,hr,eb⟩ := ih hv hy hq'
      exact ⟨b,hb,(Reach.edge ha hv e).trans hr,eb⟩

theorem pathHub_to_hub {S : Finset V} (h : PathHub G S) : Hub G S := by
  intro x hx y hy
  obtain ⟨p,hp,hint⟩ := h x hx y hy
  cases p with
  | nil => exact Or.inl rfl
  | @cons a v b e q =>
    by_cases he : v=y
    · subst v; exact Or.inr (Or.inl e)
    have hnot : x∉q.support := by
      rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_cons,List.nodup_cons] at hp
      exact hp.1
    have hq : ∀ z∈q.support,z≠y→z∈S := by
      intro z hz hne
      exact hint z (by simp [SimpleGraph.Walk.support_cons,hz]) (fun hzEq=>hnot (hzEq ▸ hz)) hne
    have hv := hq v q.start_mem_support he
    obtain ⟨c,hc,hr,ec⟩ := tail_exit q hv hy hq
    exact Or.inr (Or.inr ⟨v,hv,c,hc,e,hr,ec⟩)

theorem hub_iff_pathHub {S : Finset V} : Hub G S ↔ PathHub G S :=
  ⟨hub_to_pathHub,pathHub_to_hub⟩

#print axioms HubEq.hub_iff_pathHub
#print axioms HubEq.conn_induced
end HubEq
