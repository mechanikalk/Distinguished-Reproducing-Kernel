import ReturnPhaseUnoriented

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A unitary that fixes a reading also fixes its adjoint. -/
theorem zph_stay (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (xy : Adjoint Q e f x y) (unit : Times Q e f x y e)
    (xi : Times Q e f x i z) (ix : Times Q e f i x z) :
    CommutesAt Q e f x j := by
  obtain ⟨_,jy⟩ := p.product ij.1 xy.1
  obtain ⟨_,yj⟩ := p.product xy.1 ij.1
  obtain rfl := adjoint_unique p (xy.product p ij xi jy) (ij.product p xy ix yj)
  obtain ⟨_,xj⟩ := p.product xy.radial ij.1
  obtain ⟨_,jx⟩ := p.product ij.1 xy.radial
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).2
  have xyj := commute_reassociate p unit yj (p.unit_left ij.1)
  have eq := p.cancel_right live (p.associate xj jy xyj)
    (p.associate jx unit (p.unit_right ij.1))
  exact ⟨_,xj,eq.symm ▸ jx⟩

/-- If the image of a reading under unitary conjugation is itself
or its adjoint, the trace of the reading is fixed in either case. -/
theorem zph_trace (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (xy : Adjoint Q e f x y) (unit : Times Q e f x y e)
    (pair : ∀ {z}, Times Q e f x i z → Times Q e f i x z ∨ Times Q e f j x z)
    (sum : Plus Q e f i j t) : CommutesAt Q e f x t := by
  obtain ⟨_,xi⟩ := p.product xy.radial ij.radial
  rcases pair xi with ix|jx
  · exact skew_sum p sum ⟨_,xi,ix⟩ (zph_stay p ij xy unit xi ix)
  obtain ⟨_,xj,ix⟩ := zph_swap p ij xy unit xi jx
  obtain ⟨_,xt⟩ := p.product xy.radial sum.1
  obtain ⟨_,tx⟩ := p.product sum.1 xy.radial
  have rev := (Seed.moves p.incidence p.moves).commute p.origin sum
  have eq := p.incidence.single p.moves (p.left_dist sum xi xj xt)
    (p.right_dist rev jx ix tx)
  exact ⟨_,xt,eq.symm ▸ tx⟩

/-- The trace of a shifted norm is the trace at zero plus twice the
norm. Subtract and halve to recover the norm without a phase choice. -/
theorem zph_difference (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (xy : Adjoint Q e f x y) (unit : Times Q e f x y e)
    (pair : ∀ {a b c z}, SquareValue Q e f a →
      Plus Q e f i a b → Plus Q e f j a c →
      Times Q e f x b z → Times Q e f b x z ∨ Times Q e f c x z)
    (n : SquareValue Q e f a) : CommutesAt Q e f x a := by
  obtain ⟨_,_,uv,prod⟩ := n
  have aa := uv.product p (uv.reverse p) prod prod
  have ops := Seed.moves p.incidence p.moves
  have zero : SquareValue Q e f o := ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin ij.radial ij.1
  obtain ⟨_,ia⟩ := ops.sum_exists p.origin ij.radial aa.1
  obtain ⟨_,ja⟩ := ops.sum_exists p.origin ij.1 aa.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin aa.1 aa.1
  obtain ⟨_,both⟩ := ops.sum_exists p.origin ia.1 ja.1
  have first := zph_trace p ij xy unit (fun h => pair zero
    (ops.plus_zero ij.radial p.origin) (ops.plus_zero ij.1 p.origin) h) sum
  have last := zph_trace p (ij.add p aa ia ja) xy unit
    (fun h => pair ⟨_,_,uv,prod⟩ ia ja h) both
  exact skew_halve p xy.radial double
    (commute_remainder p (p.plus_medial sum double ia ja both) first last)

/-- Commutation with all norms implies commutation with every
self-adjoint value by polarizing at one. -/
theorem zph_fixed (p : Spine Q e f o) (rx : Radial Q e x)
    (norms : ∀ {a}, SquareValue Q e f a → CommutesAt Q e f x a)
    (aa : Adjoint Q e f a a) : CommutesAt Q e f x a := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,sq⟩ := p.product aa.1 aa.1
  obtain ⟨_,en⟩ := ops.sum_exists p.origin (.inl rfl) (product_axis sq)
  obtain ⟨_,ea⟩ := ops.sum_exists p.origin (.inl rfl) aa.1
  obtain ⟨_,w⟩ := p.product ea.1 aa.1
  obtain ⟨_,h⟩ := p.product ea.1 ea.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin aa.1 aa.1
  have ny := ops.commute p.origin (p.right_dist ea (p.unit_left aa.1) sq w)
  have t := p.plus_medial en double ea ny (p.left_dist ea (p.unit_right ea.1) w h)
  exact skew_halve p rx double (commute_remainder p t
    (skew_sum p en ⟨_,p.unit_right rx,p.unit_left rx⟩ (norms ⟨_,_,aa,sq⟩))
    (norms ⟨_,_,(adjoint_unit p).add p aa ea ea,h⟩))

#print axioms zph_stay
#print axioms zph_trace
#print axioms zph_difference
#print axioms zph_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

