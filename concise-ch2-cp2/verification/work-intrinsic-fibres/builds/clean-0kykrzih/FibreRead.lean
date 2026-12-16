import ContactEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Reverse cells supply exactly the required partners of the output
   points. No simultaneous choice of representatives is involved. -/
theorem cell_twin (r : ReturnsAt K e f o) (a : K x y z) (b : K y x w) :
    Twin (Links K) e f z w := by
  have p := r.source.diagonal.tests.1.geometry.spine
  have eq := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  exact adjoint_motion p (compact_adjoint p ((eq _ _ _).mp a) ((eq _ _ _).mp b))

theorem flag_reads_reverse (r : ReturnsAt K e f o) (y : Flag (Links K) e f)
    (read : Probes.Reads K y.point)
    (rev : ∃ g : Flag (Links K) e f → X, ∀ x, K y.point x.point (g x)) :
    Probes.Reads (Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))) y := by
  obtain ⟨F,h⟩ := read
  obtain ⟨G,l⟩ := rev
  exact ⟨fun x => ⟨F x.point,G x,cell_twin r (h x.point) (l x)⟩,fun x => h x.point⟩

theorem flag_reads_row (r : ReturnsAt K e f o) (y : Flag (Links K) e f)
    (read : Probes.Reads K y.point)
    (row : ∃ g : X → X, ∀ x, K y.point x (g x)) :
    Probes.Reads (Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))) y := by
  obtain ⟨g,h⟩ := row
  exact flag_reads_reverse r y read ⟨fun x => g x.point,fun x => h x.point⟩

/- Reading the partner column at the partner input gives the reverse
   cell, so just two original columns suffice for each flag column. -/
theorem flag_reads_pair (r : ReturnsAt K e f o) (y : Flag (Links K) e f)
    (left : Probes.Reads K y.point) (right : Probes.Reads K y.partner) :
    Probes.Reads (Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))) y := by
  obtain ⟨G,l⟩ := right
  have eq := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  refine flag_reads_reverse r y left ⟨fun x => G x.partner,?_⟩
  intro x
  exact (eq _ _ _).mpr ((paired_transpose r.source.diagonal.tests true y x _).mpr
    ((eq _ _ _).mp (l x.partner)))

theorem flag_reads_all (r : ReturnsAt K e f o) (read : ∀ v, Probes.Reads K v)
    (y : Flag (Links K) e f) :
    Probes.Reads (Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))) y :=
  flag_reads_pair r y (read y.point) (read y.partner)

theorem flag_reads (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (y : Flag (Links (Entries F)) e f) :
    Probes.Reads (Table (Entries F) (Flag.point (Q:=Links (Entries F)) (e:=e) (f:=f))) y :=
  flag_reads_row r y (entries_read F y.point) ⟨F y.point,fun _ => rfl⟩

/- In the function case a single evaluator works for all flags. Its
   first and second coordinates use the two orders of the same inputs. -/
def flag_function (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (x y : Flag (Links (Entries F)) e f) : Flag (Links (Entries F)) e f :=
  ⟨F x.point y.point,F y.point x.point,cell_twin r (x:=x.point) (y:=y.point) rfl rfl⟩

theorem flag_entries (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Agree (Table (Entries F) (Flag.point (Q:=Links (Entries F)) (e:=e) (f:=f)))
      (Entries (flag_function F r)) := by
  intro x y z
  constructor
  · intro h
    have p := r.source.diagonal.tests.1.geometry.spine
    have eq := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
    have g := (eq x.point y.point (F x.point y.point)).mp rfl
    have l := (eq y.point x.point (F y.point x.point)).mp rfl
    exact (flag_lift p).single (u:=flag_function F r x y) (v:=z)
      (compact_adjoint p g l).radial h
  intro h
  exact congrArg Flag.point (show flag_function F r x y = z from h)

#print axioms cell_twin
#print axioms flag_reads_reverse
#print axioms flag_reads_row
#print axioms flag_reads_pair
#print axioms flag_reads_all
#print axioms flag_reads
#print axioms flag_function
#print axioms flag_entries
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
