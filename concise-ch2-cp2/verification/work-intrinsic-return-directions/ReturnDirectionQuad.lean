import ReturnInteriorFixed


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Solve x(a+bx)=c+dx in the recovered arithmetic. With 2h=a-d
    take a square root s of h²+bc and set bx=s-h. -/
theorem dr_quadratic (r : ReturnsAt K e f o) (full : cl_full K)
    (ra : Radial (Links K) e a) (rb : Radial (Links K) e b)
    (rc : Radial (Links K) e c) (rd : Radial (Links K) e d)
    (nb : ¬ Origin (Links K) b) :
    ∃ x u v w z, Radial (Links K) e x ∧ Times (Links K) e f b x u ∧
      Plus (Links K) e f a u v ∧ Times (Links K) e f d x w ∧
      Plus (Links K) e f c w z ∧ Times (Links K) e f v x z := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨k,dk⟩ := op.solve p.origin rd ra
  have rk := ((plus _ _ _).mpr dk).2.1
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨_,ee⟩ := op.sum_exists p.origin re re
  have live := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  obtain ⟨h,rh,htwo,_⟩ := p.divide_right ee.1 live rk
  have hh := p.left_dist ee (p.unit_right rh) (p.unit_right rh) htwo
  obtain ⟨_,h2⟩ := p.product rh rh
  obtain ⟨_,bc⟩ := p.product rb rc
  obtain ⟨_,disc⟩ := op.sum_exists p.origin (product_axis h2) (product_axis bc)
  obtain ⟨s,ss⟩ := cl_squares r full _ disc.1
  have rs := (product_axes ss).1
  obtain ⟨y,hy⟩ := op.solve p.origin rh rs
  have ry := ((plus _ _ _).mpr hy).2.1
  -- Compare h²+bc with h²+(yh+ys).
  obtain ⟨_,hs⟩ := p.product rh rs
  obtain ⟨_,yh⟩ := p.product ry rh
  obtain ⟨_,ys⟩ := p.product ry rs
  obtain ⟨m,sh⟩ := op.sum_exists p.origin rs rh
  obtain ⟨t,ym⟩ := p.product ry sh.1
  have step₁ := p.right_dist hy h2 yh (ab hs)
  have step₂ := p.right_dist hy hs ys ss
  have step₃ := op.commute p.origin (p.left_dist sh ys yh ym)
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (product_axis h2) (product_axis ym)
  obtain rfl := p.plus_assoc step₁ step₃ step₂ sum
  have eq := op.cancel p.origin sum disc
  subst t
  -- Since y=xb and ym=bc with b live, mx=c.
  obtain ⟨x,rx,xb,_⟩ := p.divide_right rb nb ry
  obtain ⟨_,mx⟩ := p.product sh.1 rx
  obtain rfl := p.cancel_right nb (p.associate mx xb (ab ym)) (ab bc)
  -- m=(h+y)+h=k+y, hence d+m=a+y.
  obtain ⟨_,ky⟩ := op.sum_exists p.origin rk ry
  obtain rfl := p.plus_assoc hh hy ky (op.commute p.origin sh)
  obtain ⟨_,ay⟩ := op.sum_exists p.origin ra ry
  obtain ⟨_,dm⟩ := op.sum_exists p.origin rd sh.1
  obtain rfl := p.plus_assoc dk ky ay dm
  obtain ⟨_,dx⟩ := p.product rd rx
  obtain ⟨_,vx⟩ := p.product ay.1 rx
  exact ⟨_,_,_,_,_,rx,ab xb,ay,dx,op.commute p.origin (p.right_dist dm dx mx vx),vx⟩

#print axioms dr_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
