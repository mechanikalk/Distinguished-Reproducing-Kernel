import ReturnCalPoint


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

/-- A live point with a thermal response has a witness avoiding any
    prescribed point. At most one of two opposite second coordinates
    can match that point after orienting the first axis. -/
theorem ca_two (r : ReturnsAt K e f o) (nx : x≠o)
    (heat : ∃ w, Temperature.Response K e f x 3 2 w) (z : X) :
    ∃ y t, ca_leg K o x y t ∧ y≠z := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have m := (r.coupled_iff D).mp g
  have br := Transport.links m
  have nu : ¬ Origin (Links K) u := fun h => nx (p.pin ((br.origin xu).mpr h))
  obtain ⟨j,_,xx,_⟩ := rises r x
  have hu := (ordered_heat_cell r ((m.2.2 xu xu j).mp xx)).mpr ((ordered_heat_cell r xx).mp heat)
  obtain ⟨a,k,t,ra,⟨c,d,cd,prod⟩,nk,all⟩ := ca_family r ((p.aligned_axis u).mp dir) nu hu
  obtain ⟨w,zw⟩ := br.left z
  obtain ⟨_,b,gw⟩ := p.cover w
  have avoid : ∃ s h, Adjoint (Links K) e f s h ∧ Times (Links K) e f s h k ∧ s≠b := by
    rcases axis_split p cd.radial gw.2.1 with eq|ne
    · subst b
      obtain ⟨l,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
      obtain ⟨fl,ll⟩ := antipode_data p neg
      obtain ⟨s,lc⟩ := p.product fl.1 cd.radial
      obtain ⟨h,ld⟩ := p.product fl.1 cd.1
      refine ⟨s,h,fl.product p cd lc (ab ld),
        product_rectangle p ab lc ld ll prod (p.unit_left (product_axis prod)),?_⟩
      intro same
      subst s
      have nc := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nk).1
      have le := p.cancel_right nc lc (p.unit_left cd.radial)
      exact p.unit (p.double_zero ⟨o,p.origin,le ▸ neg⟩)
    exact ⟨c,d,cd,prod,ne⟩
  obtain ⟨s,h,sh,mul,diff⟩ := avoid
  obtain ⟨v,gv⟩ := p.incidence.make p.moves ra sh.radial
  obtain ⟨y,yv⟩ := br.right v
  refine ⟨y,t,(ca_carry r m xu yv).mpr (all v s h gv sh mul),?_⟩
  intro eq
  subst y
  exact diff (p.height gv gw (br.same_row yv zw))

#print axioms ca_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
