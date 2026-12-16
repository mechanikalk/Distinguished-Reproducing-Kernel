import ReturnCalPoint
import ReturnCalFresh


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

theorem ca_law (r : ReturnsAt K e f o) :
    cl_full K ↔ ((∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) :=
  (((cl_iff r).trans (script_sign_history_iff r)).trans (positive_selection r)).trans
    (ordered_thermal_iff r).symm

/-- Move representatives of a finite history using only finite induction. -/
theorem ca_map (br : Bridge Q Q D) {S : X → Prop} (fs : Batch S) :
    ∃ T, Batch T ∧ ∀ x, S x → ∃ u, T u ∧ D x u := by
  obtain ⟨U,finite,read⟩ := fs
  have h := finite (fun A => ∃ T, Batch T ∧ ∀ x, A x → ∃ u, T u ∧ D x u)
    ⟨_,⟨fun _ => False,fun _ b _ => b,fun _ => Iff.rfl⟩,fun _ hx => hx.elim⟩ (by
      intro A a ih
      obtain ⟨T,ft,l⟩ := ih
      obtain ⟨b,ab⟩ := br.left a
      refine ⟨_,Release.insert b ft,?_⟩
      rintro x (hx|rfl)
      · obtain ⟨u,tu,xu⟩ := l x hx
        exact ⟨_,.inl tu,xu⟩
      exact ⟨_,.inr rfl,ab⟩)
  obtain ⟨T,ft,h⟩ := h
  exact ⟨_,ft,fun x sx => h x ((read x).mp sx)⟩

/-- Every live endpoint has a witness outside any given finite batch of rows. -/
theorem ca_any (r : ReturnsAt K e f o) (full : cl_full K) (nx : ¬ Origin (Links K) x)
    {S : X → Prop} (fs : Batch S) :
    ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have m := (r.coupled_iff D).mp g
  have b := Transport.links m
  have nu : ¬ Origin (Links K) u := fun z => nx ((b.origin xu).mpr z)
  have ru := (r.spine.aligned_axis u).mp dir
  obtain ⟨a,k,t,ra,sk,nk,all⟩ := ca_family r ru nu (((ca_law r).mp full).1 u ru)
  obtain ⟨T,ft,map⟩ := ca_map b fs
  obtain ⟨v,c,d,gv,cd,prod,fresh⟩ := ca_fresh r full ra sk nk ft
  obtain ⟨y,yv⟩ := b.right v
  refine ⟨y,t,(ca_carry r m xu yv).mpr (all v c d gv cd prod),?_⟩
  intro z sz row
  obtain ⟨w,tw,zw⟩ := map z sz
  exact fresh w tw ((ir_push_row b yv zw).mp row)

#print axioms ca_law
#print axioms ca_map
#print axioms ca_any
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
