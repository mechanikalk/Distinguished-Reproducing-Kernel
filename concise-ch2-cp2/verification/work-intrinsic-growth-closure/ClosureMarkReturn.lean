import ClosureMarkMotion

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


/-- The first image misses every partner of e. After the second
    application it suffices to see one old neighbor of e. No
    transverse mark, length, or point equality is specified. -/
def cm_contact (K : X → X → X → Prop) (e : X) :=
  ∃ x D i j, Links K e x ∧ Coupled K D ∧ D e i ∧ D i j ∧ Links K j x ∧
    ∀ a, Partner K e a → ¬ Links K i a

theorem cm_contact_of (r : ReturnsAt K e f o) : cm_contact K e := by
  obtain ⟨x,ex,_⟩ := px_contact r
  obtain ⟨D,c,ef,fe⟩ := r.rawSwap
  exact ⟨x,D,f,e,ex,c,ef,fe,ex,
    fun a pa fa => r.spine.origin a ((total_on_line r.spine.high pa.aligned).mpr fa)⟩

/-- The named image of the first step is an admissible second mark.
    The equation may have used another representative of its line. -/
theorem cm_select (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (ex : Links K e x) (c : Coupled K D) (ei : D e i)
    (ij : D i j) (jx : Links K j x) (quiet : ∀ a, Partner K e a → ¬ Links K i a) :
    j=e ∧ Partner K f i ∧ ReturnsAt K e i o := by
  have many : ∃ a b : X, a≠b :=
    ⟨i,x,fun eq => quiet e (pair_self K e) (eq.symm ▸ links_swap ex)⟩
  have ne : ¬ Origin (Links K) e := fun no => no x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  obtain ⟨ho,rot,_⟩ := cm_axis g (pp_cover ax) near many ex
  obtain ⟨pi,pj⟩ := cm_twice g (pp_cover ax) near many ex c ei ij quiet
  have axis := pp_orbit ax ho ne
  have je := (axis.2 _ _ pj (pair_self K e)).resolve_right (fun no => no ⟨x,jx,ex⟩)
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path ex
  have sw : StableSwap K e i :=
    ⟨D,c.lift path addr,ei,je ▸ ij,fun _ _ _ _ _ => c.stable⟩
  have w : Trial K e i o := ⟨lg_constant g pop ho addr,ho,axis,rot.lift path addr,sw⟩
  exact ⟨je,pi,cm_reframe g (g.productive.mp pop) ne addr w (pair_back pi)⟩

theorem cm_return (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (test : cm_contact K e) : ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨_,_,_,_,ex,c,ei,ij,jx,quiet⟩ := test
  exact ⟨_,(cm_select g ax near ex c ei ij jx quiet).2⟩

theorem cm_exact :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧ cm_contact K e) ↔
      ∃ i, ReturnsAt K e i o := by
  constructor
  · rintro ⟨⟨_,g⟩,ax,near,test⟩
    obtain ⟨_,_,r⟩ := cm_return g ax near test
    exact ⟨_,r⟩
  rintro ⟨_,r⟩
  exact ⟨⟨_,r.2⟩,pp_axis_of r,fun x _ => r.rawOrient x,cm_contact_of r⟩

theorem cm_growth :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧ cm_contact K e ∧
      pp_grows K e o) ↔ ∃ i, pp_input K e i o := by
  constructor
  · rintro ⟨equ,ax,near,test,grow⟩
    obtain ⟨_,r⟩ := cm_exact.mp ⟨equ,ax,near,test⟩
    exact ⟨_,pp_growth.mpr ⟨r,grow⟩⟩
  rintro ⟨i,d⟩
  obtain ⟨r,grow⟩ := pp_growth.mp d
  exact ⟨⟨_,r.2⟩,pp_axis_of r,fun x _ => r.rawOrient x,cm_contact_of r,grow⟩

#print axioms cm_contact
#print axioms cm_contact_of
#print axioms cm_select
#print axioms cm_return
#print axioms cm_exact
#print axioms cm_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
