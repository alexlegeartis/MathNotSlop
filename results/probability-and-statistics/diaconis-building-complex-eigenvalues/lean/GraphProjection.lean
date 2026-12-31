import GraphCheck0
import GraphCheck1
import GraphCheck2
import GraphCheck3
import GraphCheck4
import GraphCheck5
import GraphCheck6
import GraphCheck7
import GraphCheck8

namespace DB
open Function
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem all_chunks (c:Fin 63) : chunkOK c=true := by
  fin_cases c
  · exact chunkOK0
  · exact chunkOK1
  · exact chunkOK2
  · exact chunkOK3
  · exact chunkOK4
  · exact chunkOK5
  · exact chunkOK6
  · exact chunkOK7
  · exact chunkOK8
  · exact chunkOK9
  · exact chunkOK10
  · exact chunkOK11
  · exact chunkOK12
  · exact chunkOK13
  · exact chunkOK14
  · exact chunkOK15
  · exact chunkOK16
  · exact chunkOK17
  · exact chunkOK18
  · exact chunkOK19
  · exact chunkOK20
  · exact chunkOK21
  · exact chunkOK22
  · exact chunkOK23
  · exact chunkOK24
  · exact chunkOK25
  · exact chunkOK26
  · exact chunkOK27
  · exact chunkOK28
  · exact chunkOK29
  · exact chunkOK30
  · exact chunkOK31
  · exact chunkOK32
  · exact chunkOK33
  · exact chunkOK34
  · exact chunkOK35
  · exact chunkOK36
  · exact chunkOK37
  · exact chunkOK38
  · exact chunkOK39
  · exact chunkOK40
  · exact chunkOK41
  · exact chunkOK42
  · exact chunkOK43
  · exact chunkOK44
  · exact chunkOK45
  · exact chunkOK46
  · exact chunkOK47
  · exact chunkOK48
  · exact chunkOK49
  · exact chunkOK50
  · exact chunkOK51
  · exact chunkOK52
  · exact chunkOK53
  · exact chunkOK54
  · exact chunkOK55
  · exact chunkOK56
  · exact chunkOK57
  · exact chunkOK58
  · exact chunkOK59
  · exact chunkOK60
  · exact chunkOK61
  · exact chunkOK62

theorem all_rows (i:State) : rowOK i=true := by
  obtain ⟨c,k,rfl⟩:=chunkState_cover i
  exact (List.all_eq_true.mp (all_chunks c)) k (List.mem_finRange _)

theorem panel_row (i:State) : panelOK i=true := by
  have h:=all_rows i
  simp only [rowOK,Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  exact h.1.1

theorem projection_row (i:State) : localProjectionOK i=true := by
  have h:=all_rows i
  simp only [rowOK,Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  exact h.1.2

theorem edge_row (i:State) : edgeOK i=true := by
  have h:=all_rows i
  simp only [rowOK,Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  exact h.2

theorem panel_data (i:State) (k:Kind) :
    fpkey (fpid i k)=panelKeyOf (fflag i) k ∧ ∃ q:Fin 3,fpmem (fpid i k) q=i :=
  of_decide_eq_true ((List.all_eq_true.mp (panel_row i)) k (List.mem_finRange _))

theorem proj_data (i:State) (c:Choice) :
    fresidue c (fpr i c) ∧ (fdst i c=0 ↔ fresidue c i) ∧
      (fdst i c=0→fpr i c=i) ∧
      (0<fdst i c→FastAdj i (fnxt i c) ∧ fdst (fnxt i c) c+1=fdst i c) :=
  of_decide_eq_true ((List.all_eq_true.mp (projection_row i)) c (List.mem_finRange _))

theorem panel_edge_data (i:State) (k:Kind) (j:Fin 3) (c:Choice) :
    fdst i c≤fdst (fpmem (fpid i k) j) c+1 ∧
      (fdst i c=fdst (fpmem (fpid i k) j) c+1→fpr i c=fpr (fpmem (fpid i k) j) c) := by
  have h1:=(List.all_eq_true.mp (edge_row i)) k (List.mem_finRange _)
  have h2:=(List.all_eq_true.mp h1) j (List.mem_finRange _)
  exact of_decide_eq_true ((List.all_eq_true.mp h2) c (List.mem_finRange _))

/-- The panel-key table is strictly sorted, so no collision is possible.
A single sequential list certificate is used instead of quadratic
pairwise checking. -/
theorem panel_chain : List.IsChain (·<·) ((List.finRange 315).map fpkey) := by decide

theorem panelkey_inj : Injective fpkey := by
  have hp:List.Pairwise (·<·) ((List.finRange 315).map fpkey):=List.isChain_iff_pairwise.mp panel_chain
  have hn:((List.finRange 315).map fpkey).Nodup:=hp.imp (fun h=>ne_of_lt h)
  intro i j h
  have he:((List.finRange 315).map fpkey)[i.val]'(by simp)=((List.finRange 315).map fpkey)[j.val]'(by simp):=by simpa using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 he)

/-- Every actual adjacency is a change inside one of the checked
panels. Therefore no adjacency edge can escape the local checker. -/
theorem same_panel {i j:State} (h:Adj i j) : ∃ k:Kind, fpid i k=fpid j k := by
  have hh:FastAdj i j:=(fast_adj_eq _ _).2 h
  dsimp [FastAdj] at hh
  rcases hh with ⟨hl,hp,hh⟩|⟨hl,hp,hh⟩|⟨hl,hp,hh⟩
  · refine ⟨0,panelkey_inj ?_⟩
    rw [(panel_data i 0).1,(panel_data j 0).1]
    simp [panelKeyOf,hp,hh]
  · refine ⟨1,panelkey_inj ?_⟩
    rw [(panel_data i 1).1,(panel_data j 1).1]
    simp [panelKeyOf,hl,hh]
  · refine ⟨2,panelkey_inj ?_⟩
    rw [(panel_data i 2).1,(panel_data j 2).1]
    simp [panelKeyOf,hl,hp]

theorem adj_covered {i j:State} (h:Adj i j) :
    ∃ k:Kind,∃ q:Fin 3,fpmem (fpid i k) q=j := by
  obtain ⟨k,hk⟩:=same_panel h
  obtain ⟨q,hq⟩:=(panel_data j k).2
  exact ⟨k,q,by rwa [hk]⟩

theorem actual_edge_data {i j:State} (h:Adj i j) (c:Choice) :
    fdst i c≤fdst j c+1 ∧ (fdst i c=fdst j c+1→fpr i c=fpr j c) := by
  obtain ⟨k,q,hq⟩:=adj_covered h
  simpa [hq] using panel_edge_data i k q c

/-- All four selected vertex projection maps are exactly the unique
nearest residue chamber for every actual full flag in the building. -/
theorem selected_nearest (c:Choice) :
    IsNearest Adj (residue c) (fun i=>fpr i c) := by
  apply nearest_of_certificate (d:=fun i=>fdst i c) (n:=fun i=>fnxt i c)
  · intro i; exact (fast_residue_eq _ _).1 (proj_data i c).1
  · intro i; exact (proj_data i c).2.1.trans (fast_residue_eq _ _)
  · intro i; exact (proj_data i c).2.2.1
  · intro i j h; exact (actual_edge_data h c).1
  · intro i j h; exact (actual_edge_data h c).2
  · intro i hi
    obtain ⟨ha,hd⟩:=(proj_data i c).2.2.2 hi
    exact ⟨(fast_adj_eq _ _).1 ha,hd⟩

theorem selected_valid (c:Choice) : validMask (selected c) ∧ selected c<65536 := by
  have h:∀ c:Choice,selected c∈maskList:=by decide
  exact mask_valid_of_mem (h c)

theorem selected_dimensions (c:Choice) :
    Module.finrank (ZMod 2) (maskModule (selected c) (selected_valid c).1)=
      (if c=1 then 3 else 2) := by
  apply dim_maskModule
  have h:∀ c:Choice,bitCount (selected c)=2^(if c=1 then 3 else 2):=by decide
  exact h c

theorem selected_distinct : Injective selected := by
  have h : ∀ i j : Choice, selected i=selected j → i=j := by decide
  exact fun {i j} hij => h i j hij

end DB
