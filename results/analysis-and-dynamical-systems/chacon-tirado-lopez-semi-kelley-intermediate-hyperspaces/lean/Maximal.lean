import Approximants
namespace Spiral
open Set TopologicalSpace Filter
open scoped Topology
noncomputable section

/-- Actual subcontinua of the intermediate space Y, with the inherited
Hausdorff/Vietoris topology. Members of Y need not themselves be connected. -/
abbrev Cont (Y : Set H) := {D : H2 // IsConnected (D:Set H) ∧ (D:Set H)⊆Y}

def Down {Y : Set H} (U : Set (Cont Y)) : Set (Cont Y) :=
  {D | ∃ E∈U, D.val≤E.val}

/-- Definition 3.1 of the 2021 source, using neighborhoods in C(Y). -/
def MaximalLimit {Y : Set H} (M K : Cont Y) : Prop :=
  M.val≤K.val ∧
  ∀ L : Cont Y, M.val<L.val → L.val≤K.val →
    ∃ U : Set (Cont Y), IsOpen U ∧ L∈U ∧ Down U∉𝓝 M

/-- Definition 3.15: comparability of maximal limit continua in a common K. -/
def SemiKelley (Y : Set H) : Prop :=
  ∀ M N K : Cont Y, MaximalLimit M K → MaximalLimit N K →
    M.val≤N.val ∨ N.val≤M.val

def mm {Y : Set H} (hCY : Cset⊆Y) (s : Bool) : Cont Y :=
  ⟨MM s,(Mset_connected s),(Mset_C s).trans hCY⟩
def ii {Y : Set H} (hCY : Cset⊆Y) (s : Bool) (m : ℕ) : Cont Y :=
  ⟨II s m,Iset_connected s m,(Iset_C s m).trans hCY⟩
def kk {Y : Set H} (hCY : Cset⊆Y) : Cont Y :=
  ⟨KK,K_connected,K_C.trans hCY⟩

theorem MM_le_KK (s : Bool) : MM s≤KK := Mset_subset_K s

/-- A genuinely open Vietoris neighborhood: every member is in V and
at least one member is close to the prescribed compact set B. -/
def witnessU (s : Bool) (B : H) (d : ℝ) : Set H2 :=
  {D | (D:Set H)⊆V s ∧ ((D:Set H)∩Metric.ball B (d/4)).Nonempty}

theorem witnessU_open (s : Bool) (B : H) (d : ℝ) : IsOpen (witnessU s B d) :=
  (NonemptyCompacts.isOpen_subsets_of_isOpen (V_open s)).inter
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball)

/-- No sufficiently late opposite-spiral approximant can be extended into
the chosen neighborhood, even when the extending family has disconnected
individual members. -/
theorem no_extension {Y : Set H} (hY : Y⊆Fullset) {s : Bool} {B : H} {p : P}
    (hp : p∈B) {d : ℝ} (hd : d=|rad s p-1|) (hd0 : 0<d) :
    ∃ N : ℕ, ∀ m≥N, ∀ D : Cont Y, D.val∈witnessU s B d → ¬ II s m≤D.val := by
  obtain ⟨N,hN⟩ := offset_small (show 0<d/4 by linarith)
  refine ⟨N+1,?_⟩
  intro m hm D hD hII
  have hn : 2≤m+1 := by omega
  obtain ⟨A,hA⟩ := (II s m).nonempty
  have hTrap : (D.val:Set H)⊆Wclosed s (m+1) :=
    winding_trap hn D.property.1 hD.1 (D.property.2.trans hY)
      ⟨A,hII hA,Iset_winding s m hA⟩
  obtain ⟨B',hB',hBB'⟩ := hD.2
  have hdist : dist B B'<d/4 := by rw [dist_comm]; exact Metric.mem_ball.mp hBB'
  obtain ⟨q,hq,hpq⟩ := nc_near hp hdist
  have hrad := trapped_rad (hTrap hB') hq
  have hrad' : |rad s q-1|<d/4 := by
    refine hrad.trans_lt ?_
    have HM : N+1≤m := hm
    have h : (m-1:ℕ)≥N := by omega
    have H1 := hN (m-1) h
    have HH : ((m-1:ℕ):ℝ)+1≤(m+1:ℕ)-1/2 := by
      have hh : m-1+1=m := by omega
      have hh' : ((m-1:ℕ):ℝ)+1=(m:ℝ) := by exact_mod_cast hh
      rw [hh']
      push_cast
      linarith
    exact (offset_mono HH).trans_lt H1
  have hdiff : |rad s p-rad s q|<d/4 := (rad_dist s p q).trans_lt hpq
  have H := abs_add_le (rad s p-rad s q) (rad s q-1)
  rw [show rad s p-rad s q+(rad s q-1)=rad s p-1 by ring,←hd] at H
  linarith

theorem maximal_mm {Y : Set H} (hCY : Cset⊆Y) (hY : Y⊆Fullset) (s : Bool) :
    MaximalLimit (mm hCY s) (kk hCY) := by
  refine ⟨MM_le_KK s,?_⟩
  intro L hML hLK
  have hnot : ¬L.val≤MM s := (lt_iff_le_not_ge.mp hML).2
  obtain ⟨B,hBL,hBM⟩ := not_subset.mp hnot
  have hBK : B∈K := hLK hBL
  have hp : ∃ p∈B, rad s p≠1 := by
    by_contra h
    apply hBM
    apply K_ring_exact hBK
    intro p hp
    by_contra hp'
    exact h ⟨p,hp,hp'⟩
  obtain ⟨p,hp,hpr⟩ := hp
  let d := |rad s p-1|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hpr)
  let U : Set (Cont Y) := Subtype.val ⁻¹' witnessU s B d
  refine ⟨U,(witnessU_open _ _ _).preimage continuous_subtype_val,?_,?_⟩
  · exact ⟨fun A hA => K_into_V s (hLK hA),⟨B,hBL,Metric.mem_ball.mpr (by rw [dist_self]; linarith)⟩⟩
  · intro hDown
    obtain ⟨T,hT,hTU⟩ := (mem_nhds_subtype _ (mm hCY s) (Down U)).mp hDown
    obtain ⟨ε,hε,hεT⟩ := (Metric.mem_nhds_iff (α:=H2)).mp hT
    obtain ⟨N,hN⟩ := no_extension hY hp (d:=d) rfl hd
    obtain ⟨N',hN'⟩ := offset_small hε
    let m := max N N'
    have hnear : dist (II s m) (MM s)<ε :=
      (II_MM_near s m).trans_lt (hN' m (le_max_right _ _))
    have hIn : ii hCY s m∈Down U := hTU (hεT (Metric.mem_ball.mpr hnear))
    obtain ⟨D,hDU,hExt⟩ := hIn
    exact hN m (le_max_left _ _) D hDU hExt

theorem MM_incomparable : ¬ MM false≤MM true ∧ ¬ MM true≤MM false := by
  constructor
  · intro h
    obtain ⟨A,hA⟩ := (MM false).nonempty
    exact Set.disjoint_left.mp disjoint_Msets hA (h hA)
  · intro h
    obtain ⟨A,hA⟩ := (MM true).nonempty
    exact Set.disjoint_left.mp disjoint_Msets (h hA) hA

/-- The entire original novel result: every subset between the two actual
hyperspaces fails the source comparability property. In particular this
covers every continuum intermediate space, including both endpoints. -/
theorem no_intermediate_semikelley (Y : Set H) (hCY : Cset⊆Y) (hY : Y⊆Fullset) :
    ¬ SemiKelley Y := by
  intro h
  have H := h (mm hCY false) (mm hCY true) (kk hCY) (maximal_mm hCY hY false) (maximal_mm hCY hY true)
  exact H.elim MM_incomparable.1 MM_incomparable.2

theorem full_not_semikelley : ¬ SemiKelley Fullset :=
  no_intermediate_semikelley Fullset (fun _ h => h.2) subset_rfl

#print axioms no_intermediate_semikelley
#print axioms full_not_semikelley
#print axioms maximal_mm
end
end Spiral
