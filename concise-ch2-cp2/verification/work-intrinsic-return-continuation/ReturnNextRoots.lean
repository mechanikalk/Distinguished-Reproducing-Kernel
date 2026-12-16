import ReturnNextBalance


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

/-- Equal sums and products identify the two factors up to exchange.
    Split only on the radial difference. -/
theorem nx_unordered (p : Spine Q e f o) (ab : Abelian Q e f)
    (xy : Times Q e f x y t) (cd : Times Q e f c d t)
    (sum : Plus Q e f x y a) (same : Plus Q e f c d a) :
    (x=c ∧ y=d) ∨ (x=d ∧ y=c) := by
  have op := Seed.moves p.incidence p.moves
  have ry := (product_axes xy).2
  have rc := (product_axes cd).1
  obtain ⟨z,cz⟩ := op.solve p.origin rc (product_axes xy).1
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr cz).2.1
  obtain ⟨v,zy⟩ := op.sum_exists p.origin rz ry
  obtain ⟨w,cv⟩ := op.sum_exists p.origin rc zy.1
  obtain rfl := p.plus_assoc cz zy sum cv
  obtain rfl := op.cancel p.origin cv same
  rcases p.split rz with zero|live
  · exact .inl ⟨op.single p.origin cz (op.plus_zero rc zero),
      (op.single p.origin zy (op.commute p.origin (op.plus_zero ry zero))).symm⟩
  obtain ⟨_,cy⟩ := p.product rc ry
  obtain ⟨_,yz⟩ := p.product ry rz
  obtain ⟨_,zc⟩ := p.product rz rc
  have h := p.right_dist cz cy (ab yz) xy
  have g := p.left_dist (op.commute p.origin zy) cy (ab zc) cd
  have eq := op.cancel p.origin h g
  have yc := p.cancel_right live (eq ▸ yz) (ab zc)
  exact .inr ⟨op.single p.origin cz (op.commute p.origin (yc ▸ zy)),yc⟩

/-- The two shifted magnitudes determine the trace and the norm
    jointly. Equal trace and norm then recover the unordered pair. -/
theorem nx_resolve (p : Spine Q e f o) (ab : Abelian Q e f)
    {r s r' s' x' y' : X}
    (xy : Times Q e f x y t) (uv : Times Q e f u v m)
    (rs : Times Q e f r s t) (rs' : Times Q e f r' s' m)
    (ex : Plus Q e f e a x) (ey : Plus Q e f e b y)
    (au : Plus Q e f a u e) (bv : Plus Q e f b v e)
    (er : Plus Q e f e x' r) (es : Plus Q e f e y' s)
    (ur : Plus Q e f x' r' e) (vs : Plus Q e f y' s' e) :
    (a=x' ∧ b=y') ∨ (a=y' ∧ b=x') := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have re : Radial Q e e := .inl rfl
  have ra := ((plus _ _ _).mpr au).1
  have rb := ((plus _ _ _).mpr bv).1
  have rx := ((plus _ _ _).mpr ur).1
  have ry := ((plus _ _ _).mpr vs).1
  obtain ⟨_,prod⟩ := p.product ra rb
  obtain ⟨_,sum⟩ := op.sum_exists p.origin ra rb
  obtain ⟨_,mid⟩ := op.sum_exists p.origin re (product_axis prod)
  obtain ⟨_,prod'⟩ := p.product rx ry
  obtain ⟨_,sum'⟩ := op.sum_exists p.origin rx ry
  obtain ⟨_,mid'⟩ := op.sum_exists p.origin re (product_axis prod')
  obtain ⟨lo,hi⟩ := nx_offsets p prod sum mid ex ey xy au bv uv
  obtain ⟨lo',hi'⟩ := nx_offsets p prod' sum' mid' er es rs ur vs rs'
  obtain ⟨eq,eq'⟩ := nx_middle p lo hi lo' hi'
  have same := op.cancel p.origin (eq' ▸ mid) mid'
  exact nx_unordered p ab (same ▸ prod) prod' (eq ▸ sum) sum'

#print axioms nx_unordered
#print axioms nx_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
