import Hoffman
import Approach
import Mathlib.Topology.Ultrafilter
open Set Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
def branch (ζ:ℂ) (hζ:‖ζ‖=1) (n:ℕ) : Disk := ⟨zn ζ n,zn_mem hζ n⟩
lemma atomExt_deriv {ζ:ℂ} (hζ:‖ζ‖=1) {z:ℂ} (hz:z∈D) :
    HasDerivAt (hfExt (HAtom ζ hζ)) (atom ζ z * (-(2*ζ)/(ζ-z)^2)) z := by
  apply (atom_deriv (sub_ne hζ hz)).congr_of_eventuallyEq
  filter_upwards [D_open.mem_nhds hz] with x hx
  change hfExt (HAtom ζ hζ) (⟨x,hx⟩:Disk).val=atom ζ x
  rw [hfExt_disk,HAtom_val]
lemma composed_norm {ζ:ℂ} (hζ:‖ζ‖=1) (n:ℕ) :
    ‖deriv (composed (HAtom ζ hζ) (branch ζ hζ n)) 0‖=2*Real.exp (-1) := by
  let a:=branch ζ hζ n
  have H := atomExt_deriv hζ a.property
  have H' : HasDerivAt (hfExt (HAtom ζ hζ)) (atom ζ a.val * (-(2*ζ)/(ζ-a.val)^2)) (phi a.val 0) := by simpa using H
  have E := H'.comp 0 (phi_deriv a.val)
  have he : HasDerivAt (composed (HAtom ζ hζ) a)
      ((atom ζ a.val * (-(2*ζ)/(ζ-a.val)^2)) * (a.val*conj a.val-1)) 0 := by
    simpa [composed,phi_zero] using! E
  rw [he.deriv,norm_mul,←(phi_deriv a.val).deriv,phi_deriv_norm a.property,←(atom_deriv (sub_ne hζ a.property)).deriv]
  rw [mul_comm]
  exact zn_deriv hζ n
lemma peak_part (C:CoronaInput) (P:HoffmanInput) {ζ:ℂ} (hζ:‖ζ‖=1) :
    ∃ m:M, m Z=ζ ∧ Corona m ∧
      (pull P.L m (fun n=>n (HAtom ζ hζ))) 0=Complex.exp (-1) ∧
      ‖deriv (pull P.L m (fun n=>n (HAtom ζ hζ))) 0‖=2*Real.exp (-1) := by
  letI : CompactSpace M := compact_char C
  let a := branch ζ hζ
  obtain ⟨m,_,hm⟩ := (isCompact_univ (X:=M)).exists_mapClusterPt
    (f:=(atTop:Filter ℕ)) (u:=ev∘a) (by simp)
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hm
  let l:Filter ℕ := U
  have hl:l.NeBot := inferInstanceAs (Filter.NeBot (U:Filter ℕ))
  letI : l.NeBot := hl
  have h1 : Tendsto (zn ζ) l (𝓝 (m Z)) := by
    simpa [a,branch,Function.comp_def] using (char_cont Z).continuousAt.tendsto.comp hu
  have hmz : m Z=ζ := tendsto_nhds_unique h1 ((zn_lim ζ).mono_left hU)
  let f := HAtom ζ hζ
  have hcon := P.convergence m f a l hl hu
  have hder := hcon.deriv (Eventually.of_forall fun i=>(composed_analytic f (a i)).differentiableOn) D_open
  have hlim := hder.tendsto_at D_zero
  have hnorm := hlim.norm
  have hnorm' : Tendsto (fun _ : ℕ=>2*Real.exp (-1)) l
      (𝓝 ‖deriv (pull P.L m (fun n=>n f)) 0‖) := by
    apply hnorm.congr
    intro i
    exact composed_norm hζ i
  have hv : Tendsto (fun _ : ℕ=>Complex.exp (-1)) l (𝓝 (pull P.L m (fun n=>n f) 0)) := by
    apply (hcon.tendsto_at D_zero).congr
    intro i
    change hfExt f (phi (a i).val 0)=_
    rw [phi_zero,hfExt_disk,HAtom_val]
    exact zn_atom hζ i
  exact ⟨m,hmz,unit_corona (by rwa [hmz]),(tendsto_nhds_unique hv tendsto_const_nhds),
    tendsto_nhds_unique hnorm' tendsto_const_nhds⟩
end Stroethoff
