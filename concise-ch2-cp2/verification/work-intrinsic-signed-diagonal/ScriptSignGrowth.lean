import ScriptSignDouble
import ScriptSignFilter

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- A history containing an old endpoint can be enlarged by one
    intermediate label. The same linked motion is used twice.
    This formula involves only the table, a base point and finite histories. -/
def script_sign_growth (K : X → X → X → Prop) (x : X) :=
  ∀ S : X → Prop, Batch S → (∃ y, S y ∧ Partner K x y) →
    ∃ M N z y, LinkedPair K M N ∧ M x z ∧ M z y ∧ S y ∧ ¬ S z

theorem script_sign_live (r : ReturnsAt K e f o) (growth : script_sign_growth K x) :
    ¬ Origin (Links K) x := by
  intro zero
  obtain ⟨_,_,z,_,m,xz,_,_,miss⟩ :=
    growth _ (Release.single x) ⟨x,rfl,pair_self K x⟩
  exact miss ((r.spine.pin ((m.zero xz).mp zero)).trans (r.spine.pin zero).symm)

theorem script_sign_single (r : ReturnsAt K e f o) (growth : script_sign_growth K x) :
    positive_joint K := by
  apply (script_sign_one_iff r (script_sign_live r growth)).mpr
  intro y partner
  obtain ⟨M,N,z,w,m,xz,zw,eq,_⟩ := growth _ (Release.single y) ⟨y,rfl,partner⟩
  change w=y at eq
  exact ⟨M,N,z,m,xz,eq ▸ zw⟩

/-- Filter to the orbit. Every old multiplier has two roots and
    every root has only one square. Some root escapes the finite set. -/
theorem script_sign_escape (r : ReturnsAt K e f o) (joint : positive_joint K)
    (nx : ¬ Origin (Links K) x) {S : X → Prop} (batch : Batch S)
    (old : ∃ y, S y ∧ Partner K x y) :
    ∃ M N z y, LinkedPair K M N ∧ M x z ∧ M z y ∧ S y ∧
      ∀ w, S w → ¬ SameRow (Links K) z w := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have axis (y) (hy : S y ∧ Partner K x y) :
      ∃ a, (Radial (Links K) e a ∧ ¬ Origin (Links K) a) ∧ ProjectiveScale (Links K) e a x y := by
    obtain ⟨M,_,m,xy⟩ := hy.2
    obtain ⟨a,ea⟩ := m.1.1 e
    obtain ⟨ra,na,sc⟩ := script_sign_linked_read r m ea
    exact ⟨a,⟨ra,na⟩,sc _ _ xy⟩
  obtain ⟨T,ft,live,read⟩ := script_sign_sites p nx (script_sign_filter r nx batch) axis
  obtain ⟨y,hy⟩ := old
  obtain ⟨a,_,xy⟩ := axis y hy
  obtain ⟨c,b,hc,bb,nb,no⟩ := script_sign_fresh p ab (script_sign_all_squares r joint)
    ft ⟨a,(read a).mpr ⟨y,hy,xy⟩⟩ live
  obtain ⟨w,hw,cw⟩ := (read c).mp hc
  obtain ⟨z,xz,zw⟩ := (ordered_scale_square p bb).mp cw
  obtain ⟨_,m⟩ := script_sign_linked_scale r xz.1 nb
  refine ⟨_,_,z,w,m,xz,zw,hw.1,?_⟩
  intro t st same
  have xt := script_sign_close_scale xz same
  exact no ((read b).mpr ⟨t,⟨st,_,_,m,xt⟩,xt⟩)

theorem script_sign_growth_iff (r : ReturnsAt K e f o) :
    script_sign_growth K x ↔ ¬ Origin (Links K) x ∧ positive_joint K := by
  refine ⟨fun g => ⟨script_sign_live r g,script_sign_single r g⟩,?_⟩
  rintro ⟨nx,joint⟩ S batch old
  obtain ⟨M,N,z,y,m,xz,zy,sy,new⟩ := script_sign_escape r joint nx batch old
  exact ⟨M,N,z,y,m,xz,zy,sy,fun sz => new z sz (fun _ => Iff.rfl)⟩

#print axioms script_sign_growth
#print axioms script_sign_live
#print axioms script_sign_single
#print axioms script_sign_escape
#print axioms script_sign_growth_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
