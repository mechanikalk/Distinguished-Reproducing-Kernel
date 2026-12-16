import RelationalRestore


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

local notation "L" => Links K

/-- The one observed slide and the symmetries supply translations
    from the origin to every point, without first introducing addition. -/
theorem rl_translate (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (orient : Orient K e) (m : Generation.Parallel L M) (me : M o e) (x : X) :
    ∃ T, Generation.Parallel L T ∧ T o x := by
  obtain ⟨y,⟨D,d,xy⟩,ay⟩ := orient x
  have br := Transport.links d
  rcases ax.1 y ay with eq|⟨A,B,p,ey⟩
  · subst y
    have xo := ax.pin live ((br.origin xy).mpr ho)
    subst x
    exact ⟨_,parallel_join m m,_,me,me⟩
  obtain ⟨k,ok⟩ := d.1 o
  have ko := ax.pin live ((br.origin ok).mp ho)
  subst k
  have op := parallel_join m (parallel_reverse p.parallel)
  exact ⟨_,transport_parallel br.flip op,o,y,ok,⟨e,me,ey⟩,xy⟩

/-- Detecting silence on two pencils suffices to detect any row. -/
theorem rl_separates (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (orient : Orient K e) (s : Productive K e f o) (det : Detects L e f) :
    rl_detect L e f := by
  obtain ⟨_,m,me⟩ := s.slides
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((m.along me t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v
  obtain ⟨_,p,px⟩ := rl_translate ho live ax orient m.toParallel me x
  exact detects_row det (fun _ _ => links_swap) ho live nf p px u v

theorem rl_silent (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : Detects L e f)
    (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    pp_input K e f o := by
  obtain ⟨w,live⟩ := rl_trial g part rep sweep swap ne
  have sep := rl_separates w.2.1 live w.2.2.1 w.2.2.2.1 (rl_productive g part) det
  exact rl_close g part rep sep w live

#print axioms rl_translate
#print axioms rl_separates
#print axioms rl_silent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
