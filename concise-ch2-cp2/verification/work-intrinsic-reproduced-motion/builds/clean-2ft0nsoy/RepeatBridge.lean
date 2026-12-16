import RepeatLaw
import RepeatLive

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open Common (Restrict)

theorem drop_stream (h : Common.Reporting K e o) : Reports K e o := by
  intro x
  obtain ⟨v,D,t,xv,a,U,⟨s,_⟩,rest⟩ := h x
  exact ⟨v,D,t,xv,a,U,s,rest⟩

theorem restore_stream (r : ReturnsAt K e f o) (h : Reports K e o)
    (d : ReadRows (Links K)) : Common.Reporting K e o := by
  intro x
  obtain ⟨v,D,t,xv,a,U,s,rest⟩ := h x
  exact ⟨v,D,t,xv,a,U,⟨s,live r ((read_iff r).mp d).2 (read_twin r d) s⟩,rest⟩

theorem forget (p : Common.DatumTest K e f o) : Law K e f o :=
  (Repeat.criterion K).mpr ⟨((Common.criterion K).mp p).1,drop_stream p.1,Common.shared_agree p⟩

/- This variant retains point emissions. It locates the permutation
   entirely on the returned table. In particular, no action on K or
   survival of any particular point of K is stipulated. -/
theorem reproduced (K : X → X → X → Prop) : Common.DatumTest K e f o ↔
    Common.Reporting K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
    ∃ J : X → X, (∀ {x y}, J x = J y → x=y) ∧ (∀ y, ∃ x, J x=y) ∧
      J f=f ∧ (∀ x y z, (Common.Shared K e) x y z ↔ (Common.Shared K e) (J x) (J y) (J z)) ∧
      ∃ x a b, (Common.Shared K e) x a b ∧ J x≠x := by
  constructor
  · intro p
    have eq := Common.shared_agree p
    obtain ⟨h,t,g,J,inj,onto,fixed,move,v⟩ := p
    exact ⟨h,t,g,J,inj,onto,fixed,fun x y z =>
      (eq x y z).symm.trans ((move _ _ _).trans (eq _ _ _)),v⟩
  rintro ⟨h,t,g,J,inj,onto,fixed,move,x,a,b,s,ne⟩
  have r := Common.local_geometry h g t
  have q := drop_stream h
  have eq : Agree K (Common.Shared K e) := by
    apply (fixed_hits r q).mpr
    have get {i j k : X} (v : (Common.Shared K e) i j k) := ((Repeat.simultaneous r q i j k).mp v).2
    rcases get s with d|u
    · rcases get ((move _ _ _).mp s) with m|u
      · exact (ne (m.1.trans d.1.symm)).elim
      exact u
    exact u
  exact ⟨h,t,g,J,inj,onto,fixed,fun i j k =>
    (eq i j k).trans ((move _ _ _).trans (eq _ _ _).symm),x,a,b,s,ne⟩

theorem full_of_rows (p : Law K e f o) (d : ReadRows (Links K)) :
    Common.DatumTest K e f o := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  have report := restore_stream r h d
  exact ⟨report,p.2.1,r.2,Common.moving_back r report (read_twin r d)
    (fun _ => returns p)⟩

/- Exact accounting for the additional representation principle. -/
theorem cost (K : X → X → X → Prop) :
    Law K e f o ∧ ReadRows (Links K) ↔
    Common.DatumTest K e f o ∧ StableEquality X ∧ Describe X := by
  constructor
  · rintro ⟨p,d⟩
    exact ⟨full_of_rows p d,(read_iff ((Repeat.criterion K).mp p).1).mp d⟩
  rintro ⟨p,d⟩
  exact ⟨forget p,(read_iff ((Common.criterion K).mp p).1).mpr d⟩

theorem unmarked (K : X → X → X → Prop) :
    (∃ e f o, Law K e f o ∧ ReadRows (Links K)) ↔
    (Flow.ClosedTable K ∧ WholeComparison K) ∧ StableEquality X ∧ Describe X := by
  constructor
  · rintro ⟨e,f,o,t⟩
    obtain ⟨p,d⟩ := (cost K).mp t
    exact ⟨(Common.original K).mp ⟨e,f,o,p⟩,d⟩
  rintro ⟨c,d⟩
  obtain ⟨e,f,o,p⟩ := (Common.original K).mpr c
  exact ⟨e,f,o,(cost K).mpr ⟨p,d⟩⟩

#print axioms drop_stream
#print axioms restore_stream
#print axioms forget
#print axioms reproduced
#print axioms full_of_rows
#print axioms cost
#print axioms unmarked

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
