import ReturnTrace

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

namespace SymReturn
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


/- A response only sees the graph of the table. No return, copying
   or functionality premise is needed for the two transfers below. -/
theorem trace_congr (a : Agree K L) (e : X) (U : X → X → Prop) :
    MotionTest.Trace (Links K) e U ↔ MotionTest.Trace (Links L) e U := by
  have h : Equivalent (Links K) (Links L) := fun x y =>
    or_congr (a.edges x y) (a.edges y x)
  exact ⟨trace_along h,trace_along h.reverse⟩

theorem pass_along (a : Agree K L) (e : X) (U : X → X → Prop) (c k : X)
    (M N : X → X → Prop) : Pass K e U c k M N ↔ Pass L e U c k M N := by
  have h : Equivalent (Links K) (Links L) := fun x y =>
    or_congr (a.edges x y) (a.edges y x)
  have g : LinkedPair K M N ↔ LinkedPair L M N :=
    ⟨Survival.move_pair a,Survival.move_pair (fun x y z => (a x y z).symm)⟩
  refine and_congr g (exists_congr fun z => exists_congr fun b =>
    and_congr Iff.rfl (and_congr (h.plus e c z b) ?_))
  refine forall_congr' fun j => imp_congr (h.mark e j)
    (imp_congr (later_transfer h e j k) ?_)
  exact forall_congr' fun u => imp_congr Iff.rfl
    (exists_congr fun d => exists_congr fun v =>
      and_congr (exists_congr fun n => and_congr (h.plus e j e n) (h.times e n d e))
        (and_congr (ball_transfer h e u v d) (ball_transfer h e v z d)))

theorem assignments_along (a : Agree K L) (e : X) (U : X → X → Prop) (c x y : X) :
    (Left K e U c x y ↔ Left L e U c x y) ∧
    (Right K e U c x y ↔ Right L e U c x y) := by
  have h : Equivalent (Links K) (Links L) := fun i j =>
    or_congr (a.edges i j) (a.edges j i)
  constructor
  · exact forall_congr' fun k => imp_congr (h.mark e k)
      (exists_congr fun M => exists_congr fun N =>
        and_congr (pass_along a e U c k M N) Iff.rfl)
  exact forall_congr' fun k => imp_congr (h.mark e k)
    (exists_congr fun M => exists_congr fun N =>
      and_congr (pass_along a e U c k M N) Iff.rfl)

theorem redo_along (a : Agree K L) (e : X) (U : X → X → Prop) :
    Agree (Redo K e U) (Redo L e U) :=
  fun x y z => exists_congr fun c => exists_congr fun i => exists_congr fun j =>
    and_congr (assignments_along a e U c x i).1
      (and_congr (assignments_along a e U c y j).2 (a i j z))

theorem prefix_along (a : Agree K L) (e : X) (U : X → X → Prop) (k : X) :
    Agree (PrefixRedo K e U k) (PrefixRedo L e U k) :=
  fun _ _ z => exists_congr fun c => exists_congr fun M => exists_congr fun N =>
    exists_congr fun i => exists_congr fun j =>
      and_congr (pass_along a e U c k M N)
        (and_congr Iff.rfl (and_congr Iff.rfl (a i j z)))

#print axioms trace_congr
#print axioms pass_along
#print axioms assignments_along
#print axioms redo_along
#print axioms prefix_along

variable {F G : X → X → X}

theorem readout_forward (a : Agree (Entries F) (Entries G))
    (read : RankTest.Readout F e o U) : RankTest.Readout G e o U := by
  have h : Equivalent (Links (Entries F)) (Links (Entries G)) := fun i j =>
    or_congr (a.edges i j) (a.edges j i)
  have same (x y) : F x y = G x y := (a x y _).mpr rfl
  obtain ⟨⟨x,b,pr⟩,fast,Z,init,next,emit,mate,pair,run⟩ := read
  have eq : G (G x e) (G e x) = o := by
    rw [← same x e,← same e x,← same]
    exact b
  refine ⟨⟨x,eq,?_⟩,(fast_transfer h e U).mp fast,Z,init,next,emit,mate,
    fun z => (h.star e _ _).mp (pair z),?_⟩
  · rw [← same x e]
    exact (printed_transfer h e _ U).mp pr
  intro n mn x
  apply Iff.trans (run n ((h.mark e n).mpr mn) x)
  exact exists_congr fun z => and_congr (h.recursion (fun _ _ _ => Iff.rfl) e init n z) Iff.rfl

theorem copy_along (a : Agree (Entries F) (Entries G)) (e o t : X) :
    Copies F e o t ↔ Copies G e o t := by
  have h : Equivalent (Links (Entries F)) (Links (Entries G)) := fun i j =>
    or_congr (a.edges i j) (a.edges j i)
  have read (U) : RankTest.Readout F e o U ↔ RankTest.Readout G e o U :=
    ⟨readout_forward a,readout_forward (fun x y z => (a x y z).symm)⟩
  have pair (U x y) : PairAt (Entries F) e t U o x y ↔ PairAt (Entries G) e t U o x y :=
    and_congr (assignments_along a e U o e x).1 (assignments_along a e U o t y).2
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have condition := and_congr (h.radial e x) (and_congr (h.radial e y) (a x y o))
  have action := exists_congr fun U => and_congr (read U) (or_congr (pair U x y) (pair U y x))
  exact ⟨fun p => condition.symm.trans (p.trans action),
    fun p => condition.trans (p.trans action.symm)⟩

#print axioms readout_forward
#print axioms copy_along

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
