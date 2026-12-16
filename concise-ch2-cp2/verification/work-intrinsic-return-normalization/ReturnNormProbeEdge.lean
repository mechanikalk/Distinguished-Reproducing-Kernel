import ReturnGeoEntry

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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg


/-- Any one incidence edge carried to another edge fixes the norm of
    an otherwise arbitrary scalar action. Neither edge needs to touch
    a mark or the original axis. -/
theorem nr_probe_edge (r : ReturnsAt K e f o) {A : Rc}
    (xu : ordered_geometry_action r.spine A x u)
    (yv : ordered_geometry_action r.spine A y v)
    (xy : Links K x y) (uv : Links K u v) :
    eqc (polar_code_mul r.spine A (polar_code_star r.spine A)) Ec := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨i,ri,ai,_⟩ := A.property
  obtain ⟨j,rj,aj,_⟩ := (polar_code_star p A).property
  have ij := (polar_code_star_read p ai).mp aj
  obtain ⟨m,im⟩ := p.product ri rj
  obtain ⟨a,ra,xa,_⟩ := pair_value p x y
  obtain ⟨b,rb,yb,_⟩ := pair_value p y x
  obtain ⟨c,ic⟩ := p.product ri rb
  obtain ⟨d,jd⟩ := p.product rj ra
  obtain ⟨g,ig⟩ := p.product ri (product_axis jd)
  have vx := scale_pairing_left p ((ordered_geometry_scale p ai y v).mp yv) yb ic
  obtain ⟨_,_,xv,_⟩ := pair_value p x v
  have xv' := adjoint_unique p (pair_hermitian p vx xv)
    (ij.product p (pair_hermitian p yb xa) ic (ab jd))
  have result := scale_pairing_left p ((ordered_geometry_scale p ai x u).mp xu)
    (show Projective.pairing (Links K) e x v d from xv' ▸ xv) ig
  have eo := (pair_hit p xa).mp xy
  obtain ⟨_,hx,h⟩ := (anchor_edge p.incidence p.moves anc ra).mp eo
  obtain ⟨_,hy,k⟩ := (anchor_edge p.incidence p.moves anc result.1).mp ((pair_hit p result).mp uv)
  have op := Seed.moves p.incidence p.moves
  have eq : a=g := op.cancel hx h (op.zero_unique hy hx ▸ k)
  have nz : ¬ Origin (Links K) a := fun z => z e (p.symmetric eo)
  have ma := p.associate im jd ig
  subst g
  have me := p.cancel_right nz ma (p.unit_left ra)
  exact ⟨e,(polar_code_mul_read p ai aj).mpr (me ▸ im),polar_code_one_read (Links K) e⟩

theorem nr_probe_normal (r : ReturnsAt K e f o) {A : Rc}
    (sk : eqc (polar_code_star r.spine A) (ng r.spine A)) :
    let T := ordered_geometry_action r.spine A
    ordered_phase r.spine A ↔
      ∃ x y u v, Links K x y ∧ T x u ∧ T y v ∧ Links K u v := by
  intro T
  constructor
  · intro phase
    have tr := ordered_geometry_phase_motion r phase
    obtain ⟨a,ea,_⟩ := px_contact r
    obtain ⟨u,eu⟩ := tr.1 e
    obtain ⟨v,av⟩ := tr.1 a
    exact ⟨e,a,u,v,ea,eu,av,((Transport.links tr).edge eu av).mp ea⟩
  rintro ⟨x,y,u,v,xy,xu,yv,uv⟩
  exact (ordered_geometry_phase_iff r A).mpr ⟨sk,(ordered_geometry_pole r.spine A).mpr
    (nr_probe_edge r xu yv xy uv)⟩

#print axioms nr_probe_edge
#print axioms nr_probe_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
