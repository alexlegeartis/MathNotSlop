import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Basic

noncomputable section
open Finset Set Function
namespace BCZ

-- Finite pseudometric arrays; their zero-distance quotient represents a
-- genuine nonempty finite metric space. Allowing zeros handles collapsed
-- marker factors and contraction endpoints exactly.
@[ext] structure PD (α : Type*) where
  d : α→α→ℝ
  self : ∀ x,d x x=0
  symm : ∀ x y,d x y=d y x
  tri : ∀ x y z,d x z≤d x y+d y z

def PD.Separating {α : Type*} (D : PD α) : Prop := ∀ x y,D.d x y=0→x=y

theorem PD.nonneg {α : Type*} (D : PD α) (x y:α) : 0≤D.d x y := by
  have H := D.tri x y x
  rw [D.self,D.symm y x] at H
  linarith

def PD.toPseudoMetricSpace {α:Type*} (D : PD α) : PseudoMetricSpace α where
  dist := D.d
  dist_self := D.self
  dist_comm := D.symm
  dist_triangle := D.tri

def PD.fromPseudoMetric (α:Type*) [PseudoMetricSpace α] : PD α := ⟨dist,dist_self,dist_comm,dist_triangle⟩

def PD.pull {α β : Type*} (D:PD β) (f:α→β) : PD α :=
  ⟨fun x y=>D.d (f x) (f y),fun x=>D.self _,fun x y=>D.symm _ _,fun x y z=>D.tri _ _ _⟩

def PD.scale {α:Type*} (D : PD α) (s:ℝ) (hs:0≤s) : PD α where
  d x y := s*D.d x y
  self x := by rw [D.self,mul_zero]
  symm x y := by rw [D.symm x y]
  tri x y z := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (D.tri x y z) hs

def PD.add {α:Type*} (D E:PD α) : PD α where
  d x y := D.d x y+E.d x y
  self x := by rw [D.self,E.self,add_zero]
  symm x y := by rw [D.symm x y,E.symm x y]
  tri x y z := by linarith [D.tri x y z,E.tri x y z]

def PD.mix {α:Type*} (D E:PD α) (t:ℝ) (ht:0≤t) (ht1:t≤1) : PD α :=
  (D.scale (1-t) (sub_nonneg.mpr ht1)).add (E.scale t ht)

theorem PD.mix_dist {α:Type*} (D E:PD α) (t:ℝ) (ht:0≤t) (ht1:t≤1) (x y:α) :
    (D.mix E t ht ht1).d x y=(1-t)*D.d x y+t*E.d x y := rfl

theorem PD.mix_zero {α:Type*} (D E:PD α) : D.mix E 0 (by norm_num) (by norm_num)=D := by
  ext x y; simp [PD.mix,PD.add,PD.scale]

theorem PD.mix_one {α:Type*} (D E:PD α) : D.mix E 1 (by norm_num) (by norm_num)=E := by
  ext x y; simp [PD.mix,PD.add,PD.scale]

def PD.sumProd {α β:Type*} (D : PD α) (E:PD β) : PD (α×β) :=
  (D.pull Prod.fst).add (E.pull Prod.snd)

theorem PD.sumProd_dist {α β:Type*} (D : PD α) (E:PD β) (x y:α×β) :
    (D.sumProd E).d x y=D.d x.1 y.1+E.d x.2 y.2 := rfl

theorem PD.sumProd_sep {α β:Type*} {D:PD α} {E:PD β} (hD:D.Separating) (hE:E.Separating) :
    (D.sumProd E).Separating := by
  intro x y h
  change D.d x.1 y.1+E.d x.2 y.2=0 at h
  exact Prod.ext (hD _ _ (by linarith [D.nonneg x.1 y.1,E.nonneg x.2 y.2]))
    (hE _ _ (by linarith [D.nonneg x.1 y.1,E.nonneg x.2 y.2]))

theorem PD.scale_sep {α:Type*} {D:PD α} (hD:D.Separating) {s:ℝ} (hs:0<s) :
    (D.scale s hs.le).Separating := by
  intro x y h
  exact hD x y ((mul_eq_zero.mp h).resolve_left hs.ne')

structure Code where
  n : ℕ
  hn : 0<n
  D : PD (Fin n)

instance (X:Code) : Nonempty (Fin X.n) := ⟨⟨0,X.hn⟩⟩

@[reducible] def Code.ofFinite {α:Type*} [Fintype α] [Nonempty α] (D : PD α) : Code :=
  ⟨Fintype.card α,Fintype.card_pos,D.pull (Fintype.equivFin α).symm⟩

@[reducible] def Code.equivOfFinite {α:Type*} [Fintype α] [Nonempty α] (D : PD α) :
    α≃Fin (Code.ofFinite D).n := Fintype.equivFin α

theorem Code.ofFinite_d {α:Type*} [Fintype α] [Nonempty α] (D : PD α) (x y:α) :
    (Code.ofFinite D).D.d (Code.equivOfFinite D x) (Code.equivOfFinite D y)=D.d x y := by
  change D.d ((Fintype.equivFin α).symm ((Fintype.equivFin α) x)) ((Fintype.equivFin α).symm ((Fintype.equivFin α) y)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

@[reducible] def Code.scale (X:Code) (s:ℝ) (hs:0≤s) : Code := ⟨X.n,X.hn,X.D.scale s hs⟩
@[reducible] def Code.mix (X:Code) (D:PD (Fin X.n)) (s:ℝ) (hs:0≤s) (hs1:s≤1) : Code :=
  ⟨X.n,X.hn,X.D.mix D s hs hs1⟩
@[reducible] def Code.product (X Y:Code) : Code := Code.ofFinite (X.D.sumProd Y.D)

@[reducible] def point : Code := ⟨1,by omega,⟨fun _ _=>0,fun _=>rfl,fun _ _=>rfl,fun _ _ _=>by norm_num⟩⟩

end BCZ
