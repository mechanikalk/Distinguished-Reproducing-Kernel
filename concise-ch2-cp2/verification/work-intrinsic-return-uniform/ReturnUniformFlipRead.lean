import ReturnUniformFlipStep
import ReturnUniformFlipGauge

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

variable {J : X → X → Prop}

/-- Every observed position carries a next position in the old
    scalar coordinates. Their unordered difference is a positive
    numeral doubling at every step. -/
theorem uf_flip_read (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b)
    (r : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o n z) :
    ∃ x t y v, Radial Q e x ∧ U x z ∧ Plus Q e f x x t ∧ Plus Q e f t y e ∧
      Numeral Q e f (uf_flip_size n) v ∧ (Plus Q e f x v y ∨ Plus Q e f y v x) := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have oe := op.commute p.origin (op.plus_zero re p.origin)
  refine r (fun i k => ∃ x t y v, Radial Q e x ∧ U x k ∧ Plus Q e f x x t ∧ Plus Q e f t y e ∧
      Numeral Q e f (uf_flip_size i) v ∧ (Plus Q e f x v y ∨ Plus Q e f y v x)) ?_ ?_
  · exact ⟨o,o,e,e,ro,sc_fixed p d,op.plus_zero ro p.origin,oe,⟨o,p.origin,oe⟩,.inl oe⟩
  rintro i k l ⟨x,t,y,v,rx,xk,xx,ty,nv,gap⟩ kl
  obtain ⟨y',t',yl,ry,x',ty'⟩ := uf_flip_next p h s j sep loop d ea ba ee rx xk kl
  obtain rfl := op.single p.origin xx x'
  obtain rfl := op.cancel p.origin ty ty'
  obtain ⟨u,yy⟩ := op.sum_exists p.origin ry ry
  obtain ⟨w,uw⟩ := op.solve p.origin yy.1 re
  obtain ⟨v',_,mk,only⟩ := index_value p (uf_flip_size i)
  have rv : Radial Q e v := (only _ nv).symm ▸ mk.radial
  obtain ⟨b,vv⟩ := op.sum_exists p.origin rv rv
  refine ⟨y,u,w,b,ry,yl,yy,uw,History.index_sum p nv nv vv,?_⟩
  exact gap.elim (fun xv => .inr (uf_flip_reverse p xx ty yy uw xv vv))
    (fun yv => .inl (uf_flip_reverse p yy uw xx ty yv vv))

theorem uf_flip_clock (p : Spine Q e f o) (anc : Anchor Q e) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b)
    (r : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o n z)
    (q : gr_path (Chain J (Chain (Reverse V) (Chain M U))) o m' w)
    (row : SameRow (ge_direct_twist Q J) z w) : n=m' := by
  obtain ⟨x,t,y,v,_,xz,xx,ty,nv,gap⟩ := uf_flip_read p h s j sep loop d ea ba ee r
  obtain ⟨x',t',y',v',_,xw,xx',ty',nv',gap'⟩ := uf_flip_read p h s j sep loop d ea ba ee q
  obtain rfl := sep ((ge_rows d xz xw).mpr ((ge_direct_rows s).mp row))
  have op := Seed.moves p.incidence p.moves
  obtain rfl := op.single p.origin xx xx'
  obtain rfl := op.cancel p.origin ty ty'
  have eq : v=v' := by
    rcases gap with l|l <;> rcases gap' with k|k
    · exact op.cancel p.origin l k
    · exact (uf_flip_not_both p anc nv nv' l k).elim
    · exact (uf_flip_not_both p anc nv nv' l k).elim
    exact op.cancel p.origin l k
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => ((index_order p anc nv' nv).mpr (uf_flip_less lt)).2 eq.symm)
    (Nat.le_of_not_gt fun lt => ((index_order p anc nv nv').mpr (uf_flip_less lt)).2 eq)

#print axioms uf_flip_read
#print axioms uf_flip_clock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
