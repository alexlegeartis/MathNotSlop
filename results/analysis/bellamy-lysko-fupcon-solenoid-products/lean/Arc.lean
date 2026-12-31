import Basis

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace Solenoid

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

lemma finite_preconnected_subsingleton {X:Type*} [TopologicalSpace X] [T1Space X]
    {s:Set X}(hf:s.Finite)(hc:IsPreconnected s) : s.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  let U := (s \ {x})ᶜ
  let V := ({x}:Set X)ᶜ
  have hU : IsOpen U := (hf.diff).isClosed.isOpen_compl
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hs : s⊆U∪V := by
    intro z hz
    by_cases hz':z=x
    · left; simp [U,hz']
    · right; simpa [V] using hz'
  have hu : (s∩U).Nonempty := ⟨x,hx,by simp [U]⟩
  have hv : (s∩V).Nonempty := ⟨y,hy,by simpa [V] using (fun e : y=x => hxy e.symm)⟩
  obtain ⟨z,hzs,hzu,hzv⟩ := hc U V hU hV hs hu hv
  exact hzu ⟨hzs,hzv⟩

lemma coord_add {D:Denoms}(n:ℕ)(x y:Sol D) : coord n (x+y)=coord n x+coord n y := rfl
lemma coord_sub {D:Denoms}(n:ℕ)(x y:Sol D) : coord n (x-y)=coord n x-coord n y := rfl
lemma coord_zero {D:Denoms}(n:ℕ) : coord n (0:Sol D)=0 := rfl

/-- All connected subsets of the zeroth-coordinate fiber are singletons. -/
theorem kernel_subsingleton {D:Denoms}{A:Set (Sol D)}(hA:IsPreconnected A)
    (hker:∀ x∈A,coord 0 x=0) : A.Subsingleton := by
  intro x hx y hy
  apply Subtype.ext
  funext n
  let C := coord (D:=D) n '' A
  have hc : IsPreconnected C := hA.image _ (continuous_coord D n).continuousOn
  have hf : C.Finite := (AddCircle.finite_torsion (1:ℝ) (D.pos n)).subset (by
    rintro z ⟨w,hw,rfl⟩
    change D.d n • coord n w = 0
    have H := coherent w (Nat.zero_le n)
    rw [D.d0,Nat.div_one,hker w hw] at H
    exact H)
  exact finite_preconnected_subsingleton hf hc ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

def cut : T := ((-1/2:ℝ):T)
def arc : Set T := {cut}ᶜ
lemma arc_open : IsOpen arc := isClosed_singleton.isOpen_compl
lemma cut_ne_zero : cut ≠ 0 := by
  intro he
  have h1 : (-1/2:ℝ) ∈ Ico (-1/2:ℝ) ((-1/2:ℝ)+1) := by constructor <;> norm_num
  have h2 : (0:ℝ) ∈ Ico (-1/2:ℝ) ((-1/2:ℝ)+1) := by constructor <;> norm_num
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) h1 h2).mp (by simpa [cut] using he)
  norm_num at h
lemma zero_mem_arc : (0:T) ∈ arc := by simpa [arc] using cut_ne_zero.symm

def lift (z:T) : ℝ := (AddCircle.equivIco (1:ℝ) (-1/2:ℝ) z).val
lemma lift_coe (z:T) : ((lift z:ℝ):T)=z := AddCircle.coe_equivIco (p:=(1:ℝ)) (a:=(-1/2:ℝ))
lemma lift_cont : ContinuousOn lift arc := by
  apply continuousOn_of_forall_continuousAt
  intro z hz
  exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1:ℝ) (-1/2:ℝ) hz)

def strip (D:Denoms) : Set (Sol D) := coord 0 ⁻¹' arc
lemma strip_open (D:Denoms) : IsOpen (strip D) := arc_open.preimage (continuous_coord D 0)
lemma zero_mem_strip (D:Denoms) : (0:Sol D)∈strip D := zero_mem_arc

def corrected (D:Denoms)(x:Sol D) : Sol D := x-flow D (lift (coord 0 x))
lemma corrected_cont (D:Denoms) : ContinuousOn (corrected D) (strip D) := by
  have hl : ContinuousOn (fun x:Sol D=>lift (coord 0 x)) (strip D) :=
    lift_cont.comp (continuous_coord D 0).continuousOn (fun _ hx=>hx)
  exact continuous_id.continuousOn.sub ((continuous_flow D).continuousOn.comp hl (fun _ _=>mem_univ _))
lemma corrected_ker (D:Denoms)(x:Sol D) : coord 0 (corrected D x)=0 := by
  rw [corrected,coord_sub,flow_coord,D.d0,Nat.cast_one,div_one,lift_coe,sub_self]

lemma same_zeroth_of_same {D:Denoms}{n:ℕ}{x y:Sol D}(h:coord n x=coord n y) :
    coord 0 x=coord 0 y := by rw [←coherent x (Nat.zero_le n),←coherent y (Nat.zero_le n),h]

lemma flow_integer_at (D:Denoms)(n:ℕ) : coord n (flow D (D.d n:ℝ))=0 := by
  rw [flow_coord,div_self (by exact_mod_cast (D.pos n).ne')]
  exact AddCircle.coe_period (p:=(1:ℝ))

lemma flow_notzero_at_larger (D:Denoms){n m:ℕ}(h:D.d n<D.d m) :
    flow D (D.d n:ℝ)≠0 := by
  intro he
  have hh:=congrArg (coord (D:=D) m) he
  rw [flow_coord,coord_zero] at hh
  have hx: (0:ℝ)<(D.d n:ℝ)/D.d m:=div_pos (by exact_mod_cast D.pos n) (by exact_mod_cast D.pos m)
  have hy: (D.d n:ℝ)/D.d m < 1 := (div_lt_one (by exact_mod_cast D.pos m)).mpr (by exact_mod_cast h)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_of_pos_iff (p:=(1:ℝ)) (by norm_num) hx).mp hh
  rw [nsmul_eq_mul,mul_one] at hk
  have hkp : 0<k := by exact_mod_cast (show (0:ℝ)<k by rwa [hk])
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k from hkp)
  linarith

/-- In a zeroth-coordinate open arc, every connected subset has empty
interior. This proves the chart obstruction without importing a solenoid
local-product theorem. -/
theorem no_open_in_strip {D:Denoms}(hu:Unbounded D){V:Set (Sol D)}
    (ho:IsOpen V)(hc:IsConnected V)(hsub:V⊆strip D) : False := by
  obtain ⟨x,hx⟩:=hc.nonempty
  have hpre : IsPreconnected (corrected D '' V) := hc.isPreconnected.image _ ((corrected_cont D).mono hsub)
  have hconst := kernel_subsingleton hpre (by rintro z ⟨w,hw,rfl⟩; exact corrected_ker D w)
  obtain ⟨n,hn⟩:=fiber_in_open ho hx
  obtain ⟨m,hm⟩:=hu (D.d n)
  let y:=x+flow D (D.d n:ℝ)
  have hcoord:coord n y=coord n x:=by rw [show y=x+flow D (D.d n:ℝ) from rfl,coord_add,flow_integer_at,add_zero]
  have hy:=hn y hcoord
  have hc0:=same_zeroth_of_same hcoord
  have he:=hconst ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩
  have hxy:y=x:=by
    change y-flow D (lift (coord 0 y))=x-flow D (lift (coord 0 x)) at he
    rw [hc0] at he
    exact sub_left_inj.mp he
  exact flow_notzero_at_larger D hm (add_left_cancel (show x+flow D (D.d n:ℝ)=x+0 by simpa [y] using hxy))

#print axioms no_open_in_strip
end Solenoid
