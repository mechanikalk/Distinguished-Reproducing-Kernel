import SymmetryCoreShift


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

theorem sc_local (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (xy : sx_quiet Q x y) (yz : sx_quiet Q y z) : Aligned Q x z := by
  obtain ⟨a,⟨D,d,xa⟩,ea⟩ := rot x
  have l := Transport.links d
  obtain ⟨b,yb⟩ := l.left y
  obtain ⟨c,zc⟩ := l.left z
  have g : Bridge Q Q D := ⟨l.left,l.right,fun m n =>
    (s _ _).trans ((l.edge m n).trans (s _ _).symm)⟩
  have na := fun zero => nx ((g.origin xa).mpr zero)
  have nb := fun zero => ny ((g.origin yb).mpr zero)
  obtain ⟨_,_,p,m⟩ := sc_at ((s.origin _).mp zero) ax (fun z => na ((s.origin _).mpr z)) ea
  have al (u : X) : Aligned Q e u → Aligned Q a u := fun h =>
    (aligned_change s _ _).mpr (total_on_axis (linked_reverse p) m ((aligned_change s _ _).mp h))
  have ab := sn_move_quiet g xa yb xy
  have eb : sx_quiet Q e b := by
    intro t rt hit
    obtain ⟨u,ru,row⟩ := al t ⟨_,rt,fun _ => Iff.rfl⟩
    exact ab u ru (sym _ _ ((row b).mpr (sym _ _ hit)))
  exact four_aligned g.flip xa zc
    (al _ (sx_shorten sym zero ne step r nb eb (sn_move_quiet g yb zc yz)))

theorem sc_reach (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (resolve : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) : sx_reach Q e f :=
  fun x => (resolve x).imp id fun ex =>
    sc_local sym zero ne step r s ax rot nf ne (sx_reverse sym zero step ef nf).1 ex

theorem sc_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : RawOrient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have ne : ¬ Origin (Links A) e := fun z => z _ ((s _ _).mp (sym _ _ ae))
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho ne ax h oe ao ((s _ _).mp ae) cover
  have g : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,r,k⟩ := sx_project ho ax h oe pt et cover x
    exact sx_address r k
  have small : Thin (Links A) := fun {x y} row => thin
    (fun z => (s _ _).trans ((row z).trans (s _ _).symm))
  obtain ⟨i,fi,_,p⟩ := sx_frame g (sx_vertex zero) ho small ax et rot
    (sx_detect ho ne ax pt et rot cover)
  have q := spine_under s.reverse p
  have pre := q.predecessor (bn_move_slide s.reverse ((br_slide fi).mp h)) oe ao
  exact ⟨i,q,o,a,zero,pre.1,pre.2,ae⟩

#print axioms sc_local
#print axioms sc_reach
#print axioms sc_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
