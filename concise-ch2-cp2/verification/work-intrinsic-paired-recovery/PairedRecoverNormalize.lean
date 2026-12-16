import PairedRecoverCentre
import PairedRecoverContact
import PairedRecoverBack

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open NativeIncidencePlane (Same)

theorem pr_unmarked_test (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K))
    (hist : script_sign_history K) (nx : ¬ Origin Q x) : pr_repeat Q x := by
  intro a ra na
  obtain ⟨M,N,z,m,n,h,ez,za⟩ := prb_all r eq hist _ _ nx ra na
  exact ⟨z,M,N,⟨m.1,m.2.1⟩,n,h,ez,za⟩

theorem pr_global (p : Spine Q e f o) (test : pr_repeat Q e) (d : Dilation Q D) :
    ∃ T, Dilation Q T ∧ ∀ x y z w, D x y → T x z → T z w → SameRow Q y w := by
  obtain ⟨a,ea⟩ := d.total e
  obtain ⟨b,bb⟩ := (pr_arithmetic p test).2 a (d.ray ea)
  obtain ⟨T,h,eb⟩ := p.moves.dilations b (product_axes bb).1
  refine ⟨T,h,?_⟩
  intro x y z w xy xz zw
  have sc : ProjectiveScale Q e a x y := ⟨d.ray ea,D,y,d,ea,xy,fun _ => Iff.rfl⟩
  have sq : ProjectiveScale Q e a x w := (ordered_scale_square p bb).mpr
    ⟨z,⟨h.ray eb,T,z,h,eb,xz,fun _ => Iff.rfl⟩,⟨h.ray eb,T,w,h,eb,zw,fun _ => Iff.rfl⟩⟩
  exact contact_scale_row p sc sq

theorem pr_local (p : Spine Q e f o) (test : pr_repeat Q e) : contact_repeat Q := by
  intro D d x y t xy hit
  obtain ⟨T,g,all⟩ := pr_global p test d
  obtain ⟨z,xz⟩ := g.total x
  obtain ⟨w,zw⟩ := g.total z
  exact ⟨T,z,w,g,xz,zw,(all _ _ _ _ xy xz zw t).mp hit⟩

/-- The normalized unit b is obtained on the initial ray.
    The original marking need not be normalized. -/
theorem pr_normalize (p : Spine Q e f o) (test : pr_repeat Q e)
    (edge : ∃ x y, Q x y) (free : ∀ x, Radial Q e x → ¬ Q x x) :
    ∃ b c, Radial Q e b ∧ Start Q b c o ∧ sd_probe_repeat Q b := by
  obtain ⟨ab,roots⟩ := pr_arithmetic p test
  obtain ⟨b,rb,hit⟩ := prc_contact_axis p ab roots edge free
  have normal := axial_normal p rb ((contact_iff p).mp hit)
  have nb : ¬ Origin Q b := by
    obtain ⟨_,_,_,_,_,h⟩ := id normal
    exact fun z => z _ (p.symmetric h)
  obtain ⟨c,s⟩ := remark_spine p rb nb
  have st := start_iff.mpr ((commute_presents s).mpr ⟨normal,(commute_abelian p).mpr ab⟩)
  exact ⟨b,c,rb,st,(sd_raw_iff st).mpr (pr_local p test)⟩

/-- Recover the sketch without separate assumptions of a live
    mark or any pivot motions. Only radial comparisons need reverse. -/
theorem pr_sketch (edge : ∃ x y, Q x y) (test : pr_repeat Q e)
    (ho : Origin Q o) (rev : ∀ {a x}, Radial Q e a → Q a x → Q x a)
    (axis : DistinctAxis Q e) (detect : Detects Q e f) (swap : ExchangeAxes Q e f)
    (hom : Homogeneous Q e) (step : ∃ M, Generation.Slide Q f M ∧ M o e)
    (col : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x) :
    WeakSketch Q e f o := by
  have sym {x y} (hit : Q x y) : Q y x := by
    obtain ⟨_,_,g,dx,rx⟩ := hom.transitive x
    obtain ⟨_,dy⟩ := g.left y
    exact (g.edge dy dx).mpr (rev rx ((g.edge dx dy).mp hit))
  exact ⟨ho,pr_unit edge test,rev,axis,detect,swap,hom,step,col,pr_pivot sym ho axis test⟩

#print axioms pr_unmarked_test
#print axioms pr_global
#print axioms pr_local
#print axioms pr_normalize
#print axioms pr_sketch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
