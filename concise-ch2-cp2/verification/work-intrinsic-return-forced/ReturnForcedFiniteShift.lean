import ReturnPolarityExample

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

variable {L : X → X → X → Prop} {B : X → Prop} {S : X → Prop}
open NativeIncidencePlane (Numeral)

/-- The fixed output cell is the origin against an arbitrary partner.
    Every failure of commutation produces a nontrivial quotient at
    that same cell, after shifting one input by a central numeral. -/
theorem fj_ratio_shift (g : Expansion Q K e f o B) (s : X)
    (xy : Times Q e f x y a) (yx : Times Q e f y x b) (ne : a≠b) (n : Nat) :
    ∃ w, K o s w ∧ w≠e ∧ ∃ r t u v, Numeral Q e f n r ∧ Times Q e f r y t ∧
      Plus Q e f t b u ∧ Plus Q e f t a v ∧ Times Q e f w v u := by
  have p := g.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨rx,ry⟩ := product_axes xy
  obtain ⟨r,num,mk,_⟩ := Temperature.index_value p n
  obtain ⟨t,rt⟩ := p.product mk.radial ry
  obtain ⟨z,rz⟩ := op.sum_exists p.origin mk.radial rx
  obtain ⟨v,zy⟩ := p.product rz.1 ry
  obtain ⟨u,yz⟩ := p.product ry rz.1
  have ta := p.right_dist rz rt xy zy
  have tb := p.left_dist rz (mark_central p mk rt) yx yz
  have vu : v≠u := fun h => ne (op.cancel p.origin (h ▸ ta) tb)
  obtain ⟨d,w,vd,ud,nd,_,hit,col⟩ := g.swapped (g.unit s) p.unit zy yz vu
  obtain ⟨_,_,_,dv,_,only⟩ := p.two_sided_inverse (product_axes vd).2 nd
  obtain rfl := only v (.inr vd)
  exact ⟨w,hit,fun h => col.2.1 h.symm,r,t,u,v,num,rt,tb,ta,p.inverse_undo_right dv ud⟩

/-- Cancellation of two equal nonidentity quotients recovers their
    common shift. This proof works in the absence of commutativity. -/
theorem fj_ratio_injective (p : Spine Q e f o) (ne : c≠e)
    (tx : Plus Q e f t x u) (ty : Plus Q e f t y v) (cv : Times Q e f c v u)
    (sx : Plus Q e f a x i) (sy : Plus Q e f a y j) (cj : Times Q e f c j i) :
    t=a := by
  have op := Seed.moves p.incidence p.moves
  have rt := ((op.vertical p.origin).mpr tx).axes.1
  have ra := ((op.vertical p.origin).mpr sx).axes.1
  obtain ⟨d,add⟩ := op.solve p.origin rt ra
  have rd := ((op.vertical p.origin).mpr add).axes.2.1
  obtain ⟨_,du⟩ := op.sum_exists p.origin rd tx.1
  obtain ⟨_,dv⟩ := op.sum_exists p.origin rd ty.1
  have dt := op.commute p.origin add
  obtain rfl := p.plus_assoc dt tx sx du
  obtain rfl := p.plus_assoc dt ty sy dv
  obtain ⟨_,cd⟩ := p.product (product_axes cv).1 rd
  have sum := p.left_dist dv cd cv cj
  obtain rfl := op.cancel p.origin (op.commute p.origin du) (op.commute p.origin sum)
  rcases p.split rd with z|nz
  · obtain rfl := p.pin z
    exact op.single p.origin (op.plus_zero rt p.origin) add
  exact False.elim (ne (p.cancel_right nz cd (p.unit_left rd)))

#print axioms fj_ratio_shift
#print axioms fj_ratio_injective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

