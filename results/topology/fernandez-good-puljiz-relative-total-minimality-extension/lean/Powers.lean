import Markers
import Arithmetic
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
variable {K : Type*} [TopologicalSpace K] [T2Space K] (f : K→K) (d : ℕ→K)
/-- Every arithmetic progression of shifts of any external word meets every nonempty open set. -/
lemma dense_rotPowers (y : Y f d) (hy : y∉B f d) (m : ℕ) (hm : 0<m) :
    DenseRange (fun k : ℤ=>rotY f d ((m:ℤ)*k) y) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨a,ha⟩ := (orb_dense f d).exists_mem_open hU hne
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hU
  have haO : rot a (z f d)∈O := ha
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hO _ haO
  obtain ⟨n,hn,han,hI⟩ := stage_window f d I a m
  let t:=offset f d n a
  obtain ⟨h,hh⟩ := external_occurs f d y hy (n+1)
  obtain ⟨r,hr,hres⟩ := residue_select hm (modulus_pos n) (modulus_dvd hm (by omega : m≤n+1)) (h+(t:ℤ))
  obtain ⟨p,hp,hpr⟩ := (next (stages f d n) d n).allRes r hr
  obtain ⟨k,hk⟩ := hres p hpr
  have hOcc := occurs_copy hh hp
  refine ⟨rotY f d ((m:ℤ)*k) y,?_,⟨k,rfl⟩⟩
  change rot ((m:ℤ)*k) y.val∈O
  apply hsub
  intro j hj
  let l := offset f d n (j+a)
  have hl : l<(stages f d n).w.length := offset_lt f d (hI j hj)
  have Ht : leftEnd f d n+(t:ℤ)=a := offset_add f d han
  have Hl : leftEnd f d n+(l:ℤ)=j+a := offset_add f d (hI j hj)
  have he : j+(m:ℤ)*k=h+(p:ℤ)+(l:ℤ) := by omega
  change y.val (j+(m:ℤ)*k) ∈ V j
  rw [he,hOcc l hl,← stage_occurs f d n l hl,Hl]
  exact (hV j hj).2
lemma dense_powers : DensePowers (B f d) (sys f d) := by
  intro u hu h0 m hm
  have H := dense_rotPowers f d (u 0) h0 m hm
  have he : (fun k : ℤ=>u ((m:ℤ)*k))=(fun k : ℤ=>rotY f d ((m:ℤ)*k) (u 0)) := funext (fun k=>full_eq_rot f d u hu _)
  rw [he]; exact H
lemma rot_injective (h : ℤ) : Function.Injective (rot h : Seq K→Seq K) := by
  intro u v e
  have H := congrArg (rot (-h)) e
  simpa [rot_add,rot_zero] using H
lemma period_mul {y : Seq K} {h : ℤ} (he : rot h y=y) (k : ℤ) : rot (h*k) y=y := by
  let u : ℤ→Seq K := fun j=>rot (h*j) y
  have hu : FullOrbit (rot h) u := by
    intro j; change rot h (rot (h*j) y)=rot (h*(j+1)) y
    rw [rot_add]; congr 1; ring
  have hv : FullOrbit (rot h) (fun _=>y) := fun _=>he
  have h0 : u 0=y := by simp [u,rot_zero]
  exact full_unique (rot_injective (K:=K) h) hu hv h0 k
lemma z_aperiodic {h : ℤ} (he : rot h (z f d)=z f d) : h=0 := by
  by_contra hn
  let n:=h.natAbs
  obtain ⟨s,hs⟩ := z_sample f d n 0 (by omega)
  obtain ⟨k,hlo,hhi⟩ := multiple_in_interval hn s
  let j:=(h*k-s).toNat
  have hj : j<2*n+1 := by dsimp [n,j]; omega
  have H := hs j (by simpa using hj)
  have hval : (segment f (d 0) (2*n+1))[j]'(by simpa using hj)=Sum.inl ((f^[j]) (d 0)) := by
    have H := segment_get f (d 0) hj
    rw [List.getElem?_eq_getElem (by simpa using hj)] at H
    exact Option.some.inj H
  rw [hval,show s+(j:ℤ)=h*k by dsimp [j]; omega] at H
  have E := congrFun (period_mul (K:=K) he k) 0
  change z f d (0+h*k)=z f d 0 at E
  rw [zero_add,z_mark,H] at E
  simp [mark] at E
lemma orb_injective : Function.Injective (orb f d) := by
  intro a b hab
  have H := congrArg (fun y : Y f d=>rot (-b) y.val) hab
  change rot (-b) (rot a (z f d))=rot (-b) (rot b (z f d)) at H
  rw [rot_add,rot_add,neg_add_cancel,rot_zero] at H
  have E := z_aperiodic f d H
  omega
lemma rotY_orb (h a : ℤ) : rotY f d h (orb f d a)=orb f d (h+a) := by
  apply Subtype.ext; exact rot_add h a (z f d)
lemma Y_perfect : PerfectSpace (Y f d) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro y
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply mem_closure_iff.mpr
  intro U hU hy
  obtain ⟨a,ha⟩ := (dense_rotPowers f d (orb f d 0) (orb_external f d 0) 2 (by decide)).exists_mem_open hU ⟨y,hy⟩
  obtain ⟨b,hb⟩ := (dense_rotPowers f d (orb f d 1) (orb_external f d 1) 2 (by decide)).exists_mem_open hU ⟨y,hy⟩
  rw [rotY_orb,add_zero] at ha
  rw [rotY_orb] at hb
  have hn : orb f d ((2:ℤ)*a)≠orb f d ((2:ℤ)*b+1) := by intro H; have E:=orb_injective f d H; omega
  by_cases h : orb f d ((2:ℤ)*a)=y
  · exact ⟨_,hb,by intro H; exact hn (h.trans H.symm)⟩
  · exact ⟨_,ha,h⟩
end
end FGP
