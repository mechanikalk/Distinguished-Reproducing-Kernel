import ReturnInteriorBall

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



variable {s n g : X}

/-- For a fixed d inside the unit ball, set n = 1+d. The identity
    2n = n² + (1-d²) shows n is positive in the represented order.
    Thus the surplus 3n is strictly larger than 1-d². -/
theorem it_surplus (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) (dd : Times Q e f d d k)
    (ke : NormBelow Q e f k e) (ne : k≠e)
    (ed : Plus Q e f e d n) (nn : Plus Q e f n n l)
    (ln : Plus Q e f l n g) (kg : Plus Q e f k g c) :
    NormBelow Q e f e c ∧ c≠e := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨b,sb,kb⟩ := ke
  have nb := (norm_strict p kb).mp ne
  have fn := (adjoint_unit p).add p fd ed ed
  obtain ⟨_,dn⟩ := p.product fd.1 ed.1
  obtain ⟨z,nz⟩ := p.product ed.1 ed.1
  have dk := p.left_dist ed (p.unit_right fd.1) dd dn
  have nd := p.right_dist ed (p.unit_left ed.1) dn nz
  have rb := (norm_square_fixed p sb).1
  obtain ⟨_,db⟩ := op.sum_exists p.origin dk.1 rb
  obtain rfl := (p.plus_assoc dk kb db (op.commute p.origin ed)).symm
  obtain ⟨_,zb⟩ := op.sum_exists p.origin nd.1 rb
  obtain rfl := (p.plus_assoc nd db zb nn).symm
  have sz : SquareValue Q e f z := ⟨_,_,fn,nz⟩
  have sl := square_sum p anc sz sb zb
  have nl := norm_sum_live p sb sz nb (op.commute p.origin zb)
  have nnz : ¬ Origin Q n := by
    intro zero
    obtain rfl := p.pin zero
    exact nl (op.single p.origin (op.plus_zero (zero_axis p.origin) p.origin) nn ▸ p.origin)
  have zz := op.plus_zero (zero_axis p.origin) p.origin
  have on' := (kc_double p anc ab zz nn).mp
    ⟨l,sl,op.commute p.origin (op.plus_zero nn.1 p.origin)⟩
  have lg := (norm_add_iff p (op.plus_zero nn.1 p.origin) ln).mpr on'
  have bl : NormBelow Q e f b l := ⟨_,sz,op.commute p.origin zb⟩
  refine ⟨(norm_add_iff p kb kg).mpr (norm_trans p anc bl lg),?_⟩
  intro eq
  have gb := op.cancel p.origin (eq ▸ kg) kb
  have lb : NormBelow Q e f l b := gb ▸ lg
  exact (norm_strict p (op.commute p.origin zb)).mpr (p.product_nonzero nnz nnz nz)
    (norm_antisymm p bl lb)

theorem it_safe (r : ReturnsAt K e f o) {s : X} (hs : UnitInterior (Links K) s) :
    ¬ UnitExterior (Links K) s :=
  fun out => ((fi_raw r s).mp hs).2 ((fi_out r s).mp out).1

/-- A false cubic match at an interior self-adjoint argument places
    the recovered pairing strictly outside the unit ball. -/
theorem it_escape_pair (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (inside : UnitInterior (Links K) d)
    (st : K s t u) (de : K d e u)
    (pair : Projective.pairing (Links K) e s t j) (bad : j≠d) :
    UnitExterior (Links K) j := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,fj⟩ := adjoint_exists p pair.1
  obtain ⟨_,prod⟩ := p.product pair.1 fj.1
  obtain ⟨_,sq⟩ := p.product fd.1 fd.1
  obtain ⟨_,_,_,ed,nn,ln,kg⟩ := dg_surplus r st de pair fj fd prod sq bad
  obtain ⟨le,ne⟩ := (unit_less p anc (line_pair p fd.1 fd sq)).mp inside
  exact (unit_greater p anc ab (line_pair p pair.1 fj prod)).mpr
    (it_surplus p anc ab fd sq le ne ed nn ln kg)

/-- A reversed comparison within the ball must realize the exact square.
    Even ruling out a strictly exterior first output suffices. -/
theorem it_escape (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (inside : UnitInterior (Links K) d)
    (ah : K a h s) (ha : K h a t) (st : K s t u) (de : K d e u)
    (safe : ¬ UnitExterior (Links K) s) : Times (Links K) e f s s d := by
  have p := r.spine
  have ts := Cycle.flip r ha ah
  obtain ⟨_,ss⟩ := p.product ts.1 ts.1
  have pair := line_pair p ts.1 ts ss
  rcases axis_split p pair.1 fd.1 with eq|bad
  · exact eq ▸ ss
  exact (safe ((fi_exterior r ss).mp (it_escape_pair r fd inside st de pair bad))).elim

#print axioms it_surplus
#print axioms it_safe
#print axioms it_escape_pair
#print axioms it_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
