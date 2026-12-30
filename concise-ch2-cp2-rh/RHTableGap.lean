import RHKernelBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Read the loss from the four table entries and intrinsic addition.
    There is no order, conjugation or separation condition in this graph. -/
def TableGap (Q : X → X → Prop) (K : X → X → X → Prop) (x y d : X) :=
  ∃ i j a b u t, K x x i ∧ K y y j ∧ K x y a ∧ K y x b ∧
    IntrinsicSum Q i j u ∧ IntrinsicSum Q a b t ∧ IntrinsicSum Q t d u

theorem gap_at (w : rw_marked Q e o f M D P)
    (single : ∀ x y a b, K x y a → K x y b → SameRow Q a b)
    (di : K x x i) (dj : K y y j) (ma : K x y a) (mb : K y x b)
    (sum : IntrinsicSum Q i j u) (tr : IntrinsicSum Q a b t) :
    TableGap Q K x y d ↔ IntrinsicSum Q t d u := by
  constructor
  · rintro ⟨_,_,_,_,_,_,hi,hj,ha,hb,ij,ab,loss⟩
    have right := (an_group w).single
      ((ag_rows w (single _ _ _ _ hi di) (single _ _ _ _ hj dj) am_refl).mp ij) sum
    have left := (an_group w).single
      ((ag_rows w (single _ _ _ _ ha ma) (single _ _ _ _ hb mb) am_refl).mp ab) tr
    exact (ag_rows w left am_refl right).mp loss
  exact fun h => ⟨i,j,a,b,u,t,di,dj,ma,mb,sum,tr,h⟩

theorem cell_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : CellBound Q e o x y i j a b)
    (sum : IntrinsicSum Q i j u) (tr : IntrinsicSum Q a b t) :
    ∃ d, (∀ v, IntrinsicSum Q t v u ↔ v = d) ∧ ro_real_square Q e o d ∧
      (d = o ↔ SameRow Q x y) ∧
      ((∃ v, IntrinsicSum Q u v t ∧ ro_real_square Q e o v) ↔ SameRow Q x y) := by
  obtain ⟨pi,pj,star,same,r,s,g,ij,ab,sg,ng,zero⟩ := h
  obtain ⟨d,td⟩ := (an_group w).reversible.onto t u
  obtain ⟨_,nd,eq⟩ := diagonal_balance w pi (am_star_axis w (ro_self w pj.1)) star ij ab sg ng sum tr td
  have point : SameRow Q d o ↔ SameRow Q x y :=
    ⟨fun z => zero.mp (eq.mp z).1,fun z => eq.mpr ⟨zero.mpr z,same z⟩⟩
  refine ⟨d,fun v => ⟨fun tv => pin (rw_exact pin (am_star_axis w (ro_self w nd)))
    ((an_group w).cancel tv td am_refl),fun z => by cases z; exact td⟩,nd,
    ⟨fun z => point.mp (by cases z; exact am_refl),fun z => pin (rw_exact pin (am_null w))
    (point.mpr z)⟩,?_,?_⟩
  · rintro ⟨v,uv,nv⟩
    obtain ⟨m,dv⟩ := (an_group w).reversible.toProbeSum.total d v
    have mo := (an_group w).cancel (az_rotate w td dv uv)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2 am_refl
    exact point.mp (ro_proper w nd nv ((ag_rows w am_refl am_refl mo).mp dv)).1
  intro hit
  exact ⟨o,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w (point.mpr hit)).mp td)),ro_zero⟩

theorem table_gap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (total : ∀ x y, ∃ a, K x y a)
    (single : ∀ x y a b, K x y a → K x y b → SameRow Q a b)
    (cells : ∀ i j a b, K x x i → K y y j → K x y a → K y x b → CellBound Q e o x y i j a b) :
    ∃ d, (∀ v, TableGap Q K x y v ↔ v = d) ∧ ro_real_square Q e o d ∧
      (d = o ↔ SameRow Q x y) := by
  obtain ⟨i,di⟩ := total x x
  obtain ⟨j,dj⟩ := total y y
  obtain ⟨a,ma⟩ := total x y
  obtain ⟨b,mb⟩ := total y x
  obtain ⟨u,sum⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨t,tr⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨d,at',nd,eq,_⟩ := cell_trace w pin (cells i j a b di dj ma mb) sum tr
  exact ⟨d,fun v => (gap_at w single di dj ma mb sum tr).trans (at' v),nd,eq⟩

#print axioms TableGap
#print axioms gap_at
#print axioms cell_trace
#print axioms table_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
