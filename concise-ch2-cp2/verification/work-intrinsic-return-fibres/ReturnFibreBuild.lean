import ReturnFibreInterval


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

/-- A projection realizes the specified second overlap. Its numerator
    equals the square of the intermediate height. -/
theorem fr_second (r : ReturnsAt K e f o)
    (hx : Projective.form (Links K) e true x x a)
    (hy : Projective.form (Links K) e true y y b)
    (yx : Projective.form (Links K) e true y x b)
    (ak : Times (Links K) e f a k b) : ReadS K y x k := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have read := (read_both p anc ab true ag).2
  obtain ⟨q,s,met,_⟩ := metric_value p anc y x
  suffices s=k from this ▸ (read _ _ _).mpr ⟨q,met⟩
  obtain ⟨z,⟨_,h,_,g,mul⟩,_,inv,_,form,_,star,_,prod,div,_⟩ := met
  obtain ⟨_,_,_,uy⟩ := form_value p true y y
  obtain ⟨_,_,_,ux⟩ := form_value p true x x
  have ba := (p.incidence.projective_times p.moves _ _ _).mp mul
  have den : Times (Links K) e f b a z :=
    ((uy _ h).trans (uy _ hy).symm) ▸ ((ux _ g).trans (ux _ hx).symm) ▸ ba
  have rb := (norm_square_fixed p (ca_height p anc hy)).1
  obtain ⟨_,ct⟩ := dc_cube p rb
  have bb := ca_numerator r ((ag _ _ _).mpr ⟨b,yx,ct⟩)
    ((ag _ _ _).mpr ⟨b,hy,ct⟩) hy form star prod
  have mul := p.incidence.projective_times p.moves
  have zk := p.associate den ak bb
  have ke := mul_chain p (ab zk) ((mul _ _ _).mp inv) ((mul _ _ _).mp div)
  exact p.incidence.rays.single ke (p.unit_right (product_axes ak).2)

/-- Construct a genuine intermediate point for every admissible
    factorization on the axis, including factors equal to the unit. -/
theorem fr_radial (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (ox : ReadS K o x t)
    (sh : SquareValue (Links K) e f h) (he : NormBelow (Links K) e f h e)
    (th : NormBelow (Links K) e f t h) (hk : Times (Links K) e f h k t) :
    ∃ y, ReadS K o y h ∧ ReadS K y x k := by
  let Q := Links K
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨z,xf⟩ := adjoint_exists p rx
  obtain ⟨n,xz⟩ := p.product rx xf.1
  have xx := line_pair p rx xf xz
  obtain ⟨a,en⟩ := op.sum_exists p.origin (show Radial Q e e from .inl rfl) (product_axis xz)
  have hx : Projective.form Q e true x x a := ⟨n,xx,(add _ _ _).mpr en⟩
  obtain ⟨b,bh,ak,⟨m,sm,em⟩,ba⟩ := fr_bounds p ab (ca_height p anc hx) sh he th
    ((fr_base r hx).mp ox) hk
  obtain ⟨i,u,l,_,iu,iz,il,⟨c,d,cd,prod⟩,lk⟩ := fr_radius p ab nx xf xz sm
    ((norm_add_iff p em en).mp ba)
  obtain ⟨y,gy⟩ := p.incidence.make p.moves iu.radial cd.radial
  have yx := pair_grid p gy (p.row_zero rx) xf (adjoint_zero p)
    iz (p.times_zero_right cd.radial) (op.plus_zero lk.1 p.origin)
  have yy := pair_grid p gy gy iu cd il prod lk
  have hy : Projective.form Q e true y y b := ⟨m,yy,(add _ _ _).mpr em⟩
  exact ⟨y,(fr_base r hy).mpr bh,fr_second r hx hy ⟨m,yx,(add _ _ _).mpr em⟩ ak⟩

#print axioms fr_second
#print axioms fr_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
