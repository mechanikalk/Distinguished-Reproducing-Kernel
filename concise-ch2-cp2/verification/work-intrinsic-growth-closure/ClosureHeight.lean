import ClosureAll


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

/-- Ordinary expansion alone provides an unused axial height. -/
theorem cl_height (r : ReturnsAt K e f o) {S : X → Prop} (fs : Batch S) :
    ∃ h, Radial (Links K) e h ∧ ¬ Origin (Links K) h ∧ ¬ S h := by
  obtain ⟨_,_,x,h,_,_,miss,k,_⟩ := Release.finite_return r
    (show Agree K K from fun _ _ _ => Iff.rfl) (Release.insert o fs) ⟨o,.inr rfl⟩
  exact ⟨h,lg_radial r.2 k.2.2.2,fun z => miss (.inr (r.spine.pin z)),fun h => miss (.inl h)⟩

/-- A finite set uses only finitely many heights in any transported
    frame. No global choice of representatives is required. -/
theorem cl_heights (p : Spine Q e f o) {S : X → Prop} (fs : Batch S)
    (br : Bridge Q Q D) :
    Batch (fun t => ∃ x, S x ∧ ∃ y a, D x y ∧ Grid Q e f a t y) := by
  apply script_sign_image fs (fun x t => ∃ y a, D x y ∧ Grid Q e f a t y)
  · intro x _
    obtain ⟨y,xy⟩ := br.left x
    obtain ⟨a,b,g⟩ := p.cover y
    exact ⟨b,y,a,xy,g⟩
  rintro x _ b t ⟨y,_,xy,g⟩ ⟨z,_,xz,h⟩
  exact p.height g h (br.same_row xy xz)

/-- The first coordinate is set by the pairing. The unused height
    makes the other argument independent of all old rows. -/
theorem cl_lift (p : Spine Q e f o)
    (ry : Radial Q e y) (ny : ¬ Origin Q y)
    (ra : Radial Q e a) (rh : Radial Q e h) :
    ∃ z b, Grid Q e f b h z ∧ Projective.pairing Q e z y a := by
  obtain ⟨_,adj⟩ := adjoint_exists p ry
  obtain ⟨b,rb,bt,_⟩ := p.divide_right adj.1 (adj.live p ny) ra
  obtain ⟨z,g⟩ := p.incidence.make p.moves rb rh
  exact ⟨z,b,g,pair_grid p g (p.row_zero ry) adj (adjoint_zero p) bt
    (p.times_zero_right rh) ((Seed.moves p.incidence p.moves).plus_zero ra p.origin)⟩

/-- Every emitted label occurs at every live anchor, with the other
    endpoint outside an arbitrary finite family of incidence rows.
    Reversal at that endpoint simultaneously recovers the old reverse. -/
theorem cl_at (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (ab : K a b u) (ba : K b a v) {S : X → Prop} (fs : Batch S) :
    ∃ x, K x y u ∧ K y x v ∧ ∀ t, S t → ¬ SameRow (Links K) x t := by
  have p := r.spine
  obtain ⟨y',D,c,yy,al⟩ := r.rawOrient y
  have tr := (r.coupled_iff D).mp c
  have br := c.bridge
  obtain ⟨h,rh,_,fresh⟩ := cl_height r (cl_heights p fs br)
  obtain ⟨q,rq,pair,_⟩ := pair_value p a b
  obtain ⟨z,j,g,zy⟩ := cl_lift p ((p.aligned_axis _).mp al)
    (fun t => ny ((br.origin yy).mpr t)) rq rh
  obtain ⟨x,xz⟩ := br.right z
  have xy := (tr.2.2 xz yy u).mpr (Range.copy_entry r ab pair zy)
  obtain ⟨w,yx⟩ := Escape.table_value r y x
  have wv := adjoint_unique p (Cycle.flip r xy yx) (Cycle.flip r ab ba)
  refine ⟨x,xy,wv ▸ yx,?_⟩
  intro t st same
  obtain ⟨l,tl⟩ := br.left t
  obtain ⟨_,_,gg⟩ := p.cover l
  have zl : SameRow (Links K) z l := by
    intro m
    obtain ⟨n,nm⟩ := br.right m
    exact (br.edge xz nm).symm.trans ((same n).trans (br.edge tl nm))
  exact fresh ⟨t,st,l,_,tl,(p.height g gg zl).symm ▸ gg⟩

#print axioms cl_height
#print axioms cl_heights
#print axioms cl_lift
#print axioms cl_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
