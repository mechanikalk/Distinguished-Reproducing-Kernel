import ScriptSignPair
import ScriptSignLink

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

/-- A two-step match at one live row pins the multiplier of a
    linked pair everywhere. The second leg then follows from the
    old comparisons. Both lifts include every original endpoint. -/
theorem script_sign_double (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (m : LinkedPair K M N) (xy : M x y) (uv : LinkedPair K U V) (xz : U x z) (zy : U z y) :
    ∃ A B, LinkedPair K A B ∧ A x z ∧ A z y ∧
      (∀ i j, Chain A A i j ↔ SaturateRows (Links K) M i j) ∧
      (∀ i j, Chain B B i j ↔ SaturateRows (Links K) N i j) := by
  have p := r.spine
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨b,eb⟩ := uv.1.1 e
  obtain ⟨c,ec⟩ := uv.2.1.1 e
  have both := script_sign_linked_both r uv eb ec
  obtain ⟨rb,_,sc⟩ := script_sign_linked_read r uv eb
  have first := sc _ _ xz
  have last := sc _ _ zy
  obtain ⟨d,bb⟩ := p.product rb rb
  have whole := (ordered_scale_square p bb).mpr ⟨_,first,last⟩
  have da := ordered_scale_unique p nx whole
    ((script_sign_linked_read r m ea).2.2 _ _ xy) (fun _ => Iff.rfl)
  subst d
  have twice := linked_join both both
  have row (i j : X) : Chain (ProjectiveScale (Links K) e b)
      (ProjectiveScale (Links K) e b) i j ↔ SaturateRows (Links K) M i j :=
    (ordered_scale_square p bb).symm.trans (script_sign_linked_rows r m ea i j)
  refine ⟨_,_,both,first,last,row,script_sign_leg m twice ?_ ?_⟩
  · exact fun i j ij => (row i j).mpr ⟨j,ij,fun _ => Iff.rfl⟩
  rintro i j k ⟨u,iu,uj⟩ jk
  exact ⟨_,iu,script_sign_close_scale uj jk⟩

/-- Only a single input and a single output of a linked motion
    are requested at a time. -/
theorem script_sign_one_iff (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    positive_joint K ↔ ∀ y, Partner K x y → ∃ M N z, LinkedPair K M N ∧ M x z ∧ M z y := by
  have p := r.spine
  constructor
  · rintro joint y ⟨M,N,m,xy⟩
    obtain ⟨a,ea⟩ := m.1.1 e
    obtain ⟨ra,na,sc⟩ := script_sign_linked_read r m ea
    obtain ⟨b,bb⟩ := script_sign_all_squares r joint a ra
    have rb := (product_axes bb).1
    have nb : ¬ Origin (Links K) b := by
      intro zero
      obtain rfl := p.pin zero
      exact na ((p.incidence.rays.single bb (p.times_zero_left rb)).symm ▸ p.origin)
    obtain ⟨_,u⟩ := script_sign_linked_scale r rb nb
    obtain ⟨z,xz,zy⟩ := (ordered_scale_square p bb).mp (sc _ _ xy)
    exact ⟨_,_,z,u,xz,zy⟩
  intro half
  apply script_sign_from_squares r
  intro c rc
  rcases p.split rc with zero|nc
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left rc⟩
  obtain ⟨N,n⟩ := script_sign_linked_scale r rc nc
  obtain ⟨y,xy⟩ := n.1.1 x
  obtain ⟨M,V,z,m,xz,zy⟩ := half y ⟨_,_,n,xy⟩
  obtain ⟨b,eb⟩ := m.1.1 e
  obtain ⟨rb,_,sc⟩ := script_sign_linked_read r m eb
  obtain ⟨d,bb⟩ := p.product rb rb
  have same := (ordered_scale_square p bb).mpr ⟨z,sc _ _ xz,sc _ _ zy⟩
  exact ⟨b,ordered_scale_unique p nx same xy (fun _ => Iff.rfl) ▸ bb⟩

#print axioms script_sign_double
#print axioms script_sign_one_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
