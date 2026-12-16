import ReturnNormRealize
import ReturnNormProbeProducts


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

/-- One equality of diagonal table readings encodes a thermal
    response at m. The exponents need not be fixed in advance. -/
def nr_meet (K : X → X → X → Prop) (e m : X) :=
  ∃ a y t u, K m m a ∧ K y y t ∧ K t t u ∧ K a e u

theorem nr_meet_iff (r : ReturnsAt K e f o) :
    nr_meet K e m ↔ ∃ w, Temperature.Response K e f m 3 2 w := by
  constructor
  · rintro ⟨_,_,_,_,ma,yt,tu,ae⟩
    exact (positive_heat_iff r ma).mp ⟨_,_,_,yt,tu,ae⟩
  intro resp
  obtain ⟨_,_,ma,_⟩ := rises r m
  obtain ⟨_,_,_,yt,tu,ae⟩ := (positive_heat_iff r ma).mpr resp
  exact ⟨_,_,_,_,ma,yt,tu,ae⟩

theorem nr_exponents (r : ReturnsAt K e f o) :
    nr_meet K e m ↔ ∃ (n k : Nat) (w : X), 0 < k ∧ k+k < n+n+1 ∧
      Temperature.Response K e f m (n+n+1) (k+k) w :=
  (nr_meet_iff r).trans (joint_closure_temperature r m)

/-- Exact existence criterion with just one nonzero midpoint. -/
theorem nr_single (r : ReturnsAt K e f o) :
    let Q := Links K
    (∃ D, ordered_products r.spine D) ↔
      ∃ x y m d, K x y o ∧ Times Q e f x y e ∧
        Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧ nr_meet K e m := by
  intro Q
  constructor
  · rintro ⟨D,good⟩
    obtain ⟨A,ph,_⟩ := (ordered_products_iff r D).mp good
    obtain ⟨_,_,ai,_⟩ := A.property
    obtain ⟨p,anc,ab,_⟩ := geometry r
    obtain ⟨_,_,_,su,uv,ne⟩ := nr_two p anc ab
    obtain ⟨_,_,_,_,_,_,hit,inv,mx,ym,nm,_,_,heat⟩ :=
      nr_realize r (ordered_split_axis p ai ph) su uv ne
    exact ⟨_,_,_,_,hit,inv,mx,ym,nm,(nr_meet_iff r).mpr heat⟩
  rintro ⟨_,_,_,_,hit,inv,mx,ym,_,meet⟩
  obtain ⟨_,_,_,_,_,_,_,prod,_⟩ := nr_products r hit inv mx ym ((nr_meet_iff r).mp meet)
  exact ⟨_,prod⟩

#print axioms nr_meet
#print axioms nr_meet_iff
#print axioms nr_exponents
#print axioms nr_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
