import ReturnKeepQuiet
import ReturnKeepScan
import ReturnKeepSingle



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


variable {L A B : X → X → X → Prop}


/-- All possible stops for one trial agree. They cannot mix a short
    finished scan with one that continues at another orbit position. -/
theorem kp_stop (w : Trial K e f o) (g : Expansion (Links K) L e f o (JointStop K e f o))
    (a : JointStop K e f o x) (b : JointStop K e f o y) : x=y := by
  have p := g.spine
  rcases kp_cases p g.contact w a with ⟨rfl,_⟩|⟨s,i,hi,si⟩|⟨d,i,hi,ni⟩
  · exact (g.not_initial a).elim
  · rcases kp_cases p g.contact w b with ⟨rfl,_⟩|⟨r,_⟩|⟨_,j,hj,nj⟩
    · exact (g.not_initial b).elim
    · exact entry_unique p ((shift_entry p _ _ _).mpr (p.unit_form s))
        ((shift_entry p _ _ _).mpr (p.unit_form r))
    exact (nj (kp_quiet p hi hj si)).elim
  rcases kp_cases p g.contact w b with ⟨rfl,_⟩|⟨_,j,hj,sj⟩|⟨r,_⟩
  · exact (g.not_initial b).elim
  · exact (ni (kp_quiet p hj hi sj)).elim
  exact (exhaustion_rigid p g.contact r).2.2 x d

/-- Reading the constant row at one input detects every other
    candidate at that row and suffices for scalar commutativity. -/
theorem kp_commute {T : X → Prop} (g : Expansion Q L e f o T)
    (un : ∀ z, ConstantRow L o z → z=e) : Abelian Q e f := by
  apply g.recognized_iff.mp
  obtain ⟨_,v,_,_,_,hit⟩ := g.contact
  refine ⟨v,e,hit,⟨o,e,g.unit e⟩,?_⟩
  intro z same
  have eq := un z (fun y => (same o y).mp (g.unit y))
  exact eq.symm ▸ hit

theorem kp_functional (w : Trial K e f o)
    (g : Expansion (Links K) L e f o (JointStop K e f o))
    (un : ∀ z, ConstantRow L o z → z=e) (x y z u : X) (k : L x y z) (l : L x y u) :
    z=u := by
  have ab : Abelian (Links K) e f := kp_commute g un
  have d := kp_closed g ab
  exact kp_single d.1 ab (fun _ _ a b =>
    kp_stop w g (g.selected d.2 _ a) (g.selected d.2 _ b)) x y z u k l

#print axioms kp_stop
#print axioms kp_commute
#print axioms kp_functional
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
