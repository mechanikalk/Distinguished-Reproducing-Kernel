import ReturnFibreInfinite
import ReturnFibreOptimum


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

/-- A single asymmetric comparison suffices to rotate a circle of
    nonzero radius past any finite set, without a global root assumption. -/
theorem fr_rotate (r : ReturnsAt K e f o) (asym : ∃ x y s t, K x y s ∧ K y x t ∧ s≠t)
    (ra : Radial (Links K) e a) (sk : SquareValue (Links K) e f k)
    (nk : ¬ Origin (Links K) k) {S : X → Prop} (batch : Batch S) :
    ∃ y c d, Grid (Links K) e f a c y ∧ Adjoint (Links K) e f c d ∧
      Times (Links K) e f c d k ∧ (∀ z, S z → ¬ SameRow (Links K) y z) := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨b,m,bm,prod⟩ := sk
  have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nk).1
  obtain ⟨U,fu,_,unit,cover⟩ := ca_excluded p bm.radial nb batch
  obtain ⟨_,_,_,_,xy,yx,ne⟩ := asym
  obtain ⟨x,ux,fresh⟩ := fr_infinite r (Cycle.flip r xy yx) ne fu unit
  obtain ⟨v,xv,one⟩ := id ux
  obtain ⟨c,xb⟩ := p.product xv.radial bm.radial
  obtain ⟨d,vm⟩ := p.product xv.1 bm.1
  obtain ⟨y,gy⟩ := p.incidence.make p.moves ra (product_axis xb)
  refine ⟨y,c,d,gy,xv.product p bm xb (ab vm),
    product_rectangle p ab xb vm one prod (p.unit_left (product_axis prod)),?_⟩
  intro z sz row
  obtain ⟨_,_,gz⟩ := p.cover z
  exact fresh (cover sz gz (p.height gy gz row ▸ xb) ux)

/-- Transfer only the response at this endpoint to its own axis.
    The rest of the table need not attain any optimum. -/
theorem fr_burst (r : ReturnsAt K e f o) (asym : ∃ x y s t, K x y s ∧ K y x t ∧ s≠t)
    (heat : ∃ w, Temperature.Response K e f x 3 2 w) (nx : ¬ Origin (Links K) x)
    {S : X → Prop} (fs : Batch S) :
    ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have m := (r.coupled_iff D).mp g
  have b := Transport.links m
  have nu : ¬ Origin (Links K) u := fun z => nx ((b.origin xu).mpr z)
  have ru := (r.spine.aligned_axis u).mp dir
  obtain ⟨j,_,xx,_⟩ := rises r x
  have uu := (m.2.2 xu xu j).mp xx
  have hu := (ordered_heat_cell r uu).mpr ((ordered_heat_cell r xx).mp heat)
  obtain ⟨a,k,t,ra,sk,nk,all⟩ := ca_family r ru nu hu
  obtain ⟨T,ft,map⟩ := ca_map b fs
  obtain ⟨v,c,d,gv,cd,prod,fresh⟩ := fr_rotate r asym ra sk nk ft
  obtain ⟨y,yv⟩ := b.right v
  refine ⟨y,t,(ca_carry r m xu yv).mpr (all v c d gv cd prod),?_⟩
  intro z sz row
  obtain ⟨w,tw,zw⟩ := map z sz
  exact fresh w tw ((ir_push_row b yv zw).mp row)

#print axioms fr_rotate
#print axioms fr_burst
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
