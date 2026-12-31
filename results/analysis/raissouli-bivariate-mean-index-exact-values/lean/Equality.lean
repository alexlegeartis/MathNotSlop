import ProfileIndex
import Signs
noncomputable section
open Real Set Filter Function
open scoped Topology
namespace Raissouli

def product (F G:ℝ→ℝ) : ℝ→ℝ := fun t=>F t*G t

theorem w_product {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t) (t:Pos) :
    w (product F G) t=w F t+w G t := by
  unfold w product
  rw [Real.log_mul (hf t t.2.le).ne' (hg t t.2.le).ne',add_div]

theorem product_bdd {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t)
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|)) :
    BddAbove (Set.range fun t:Pos=>|w (product F G) t|) := by
  apply amp_bdd (a:=amplitude F+amplitude G)
  intro t
  rw [w_product hf hg]
  exact (abs_add_le ..).trans (add_le_add (amp_bound hF t) (amp_bound hG t))

theorem amplitude_triangle {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t)
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|)) :
    amplitude (product F G)≤amplitude F+amplitude G := by
  apply amp_le
  intro t
  rw [w_product hf hg]
  exact (abs_add_le ..).trans (add_le_add (amp_bound hF t) (amp_bound hG t))

theorem near_of_equality {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t)
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|))
    (h:amplitude (product F G)=amplitude F+amplitude G) :
    MeanAux.near (w F) (w G) (amplitude F) (amplitude G) 1 ∨
    MeanAux.near (w F) (w G) (amplitude F) (amplitude G) (-1) := by
  apply MeanAux.signs (w F) (w G) (amplitude F) (amplitude G) (amp_bound hF) (amp_bound hG)
  intro ε hε
  have H : amplitude F+amplitude G-ε<amplitude (product F G) := by linarith
  obtain ⟨x,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) H
  change amplitude F+amplitude G-ε < |w (product F G) t| at ht
  exact ⟨t,by rwa [w_product hf hg] at ht⟩

theorem equality_of_near {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t)
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|))
    {s:ℝ} (hs:s=1∨s= -1) (h:MeanAux.near (w F) (w G) (amplitude F) (amplitude G) s) :
    amplitude (product F G)=amplitude F+amplitude G := by
  apply le_antisymm (amplitude_triangle hf hg hF hG)
  by_contra! hn
  let ε := (amplitude F+amplitude G-amplitude (product F G))/3
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨t,ht,ht'⟩ := h ε hε
  have H := amp_bound (product_bdd hf hg hF hG) t
  rw [w_product hf hg] at H
  obtain ⟨hl,hu⟩ := abs_le.mp H
  rcases hs with rfl|rfl <;> dsimp [ε] at ht ht' <;> linarith

theorem near_to_sequence {F G:ℝ→ℝ}
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|))
    {s:ℝ} (hs:s=1∨s= -1) (h:MeanAux.near (w F) (w G) (amplitude F) (amplitude G) s) :
    ∃ seq:ℕ→Pos,
      Tendsto (fun n=>s*w F (seq n)) atTop (𝓝 (amplitude F)) ∧
      Tendsto (fun n=>s*w G (seq n)) atTop (𝓝 (amplitude G)) := by
  have H (n:ℕ) := h (1/((n:ℝ)+1)) (by positivity)
  choose seq h1 h2 using H
  have hl (a:ℝ) : Tendsto (fun n:ℕ=>a-1/((n:ℝ)+1)) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _:ℕ=>a) atTop (𝓝 a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  have ub {F:ℝ→ℝ} (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (t:Pos) :
      s*w F t≤amplitude F := by
    have H := abs_le.mp (amp_bound hF t)
    rcases hs with rfl|rfl <;> linarith [H.1,H.2]
  refine ⟨seq,?_ ,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hl _) tendsto_const_nhds
      (fun n=>(h1 n).le) (fun n=>ub hF (seq n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hl _) tendsto_const_nhds
      (fun n=>(h2 n).le) (fun n=>ub hG (seq n))

theorem sequence_to_near {F G:ℝ→ℝ} {s:ℝ} {seq:ℕ→Pos}
    (hF:Tendsto (fun n=>s*w F (seq n)) atTop (𝓝 (amplitude F)))
    (hG:Tendsto (fun n=>s*w G (seq n)) atTop (𝓝 (amplitude G))) :
    MeanAux.near (w F) (w G) (amplitude F) (amplitude G) s := by
  intro ε hε
  have h1 := hF.eventually (Ioi_mem_nhds (show amplitude F-ε<amplitude F by linarith))
  have h2 := hG.eventually (Ioi_mem_nhds (show amplitude G-ε<amplitude G by linarith))
  obtain ⟨n,hn⟩ := (h1.and h2).exists
  exact ⟨seq n,hn⟩

theorem amplitude_equality_iff {F G:ℝ→ℝ} (hf:∀ t,0≤t→0<F t) (hg:∀ t,0≤t→0<G t)
    (hF:BddAbove (Set.range fun t:Pos=>|w F t|)) (hG:BddAbove (Set.range fun t:Pos=>|w G t|)) :
    amplitude (product F G)=amplitude F+amplitude G ↔
      ∃ s:ℝ,(s=1∨s= -1) ∧ ∃ seq:ℕ→Pos,
        Tendsto (fun n=>s*w F (seq n)) atTop (𝓝 (amplitude F)) ∧
        Tendsto (fun n=>s*w G (seq n)) atTop (𝓝 (amplitude G)) := by
  constructor
  · intro h
    rcases near_of_equality hf hg hF hG h with h1|h2
    · exact ⟨1,Or.inl rfl,near_to_sequence hF hG (Or.inl rfl) h1⟩
    · exact ⟨-1,Or.inr rfl,near_to_sequence hF hG (Or.inr rfl) h2⟩
  · rintro ⟨s,hs,seq,h1,h2⟩
    exact equality_of_near hf hg hF hG hs (sequence_to_near h1 h2)

end Raissouli
