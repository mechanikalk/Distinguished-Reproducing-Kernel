import ExtendMix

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

namespace ExtensionTest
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

/- Witnesses may vary with the mark and between the two arguments. -/
def PairAt (K : X → X → X → Prop) (e t : X) (U : X → X → Prop) (c x y : X) :=
  Left K e U c e x ∧ Right K e U c t y

/- No restriction is placed on t in advance. -/
def Copies (F : X → X → X) (e o t : X) :=
  let K := Entries F
  let P := Links K
  ∀ x y, (Radial P e x ∧ Radial P e y ∧ F x y=o) ↔
    ∃ U, RankTest.Readout F e o U ∧ (PairAt K e t U o x y ∨ PairAt K e t U o y x)

/- No output label is requested, and the offset may change. -/
def Extends (F : X → X → X) (e o t : X) :=
  ∀ U, RankTest.Readout F e o U → ∃ c x y, PairAt (Entries F) e t U c x y

def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ ∃ t, Copies F e o t ∧ Extends F e o t

variable {F : X → X → X}

theorem pair_sound (h : Copies F e o t) (u : RankTest.Readout F e o U)
    (q : PairAt (Entries F) e t U o x y) :
    let P := Links (Entries F)
    Radial P e x ∧ Radial P e y ∧ F x y=o :=
  (h x y).mpr ⟨U,u,.inl q⟩

theorem pair_exists (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    ∃ U x y, RankTest.Readout F e o U ∧ PairAt (Entries F) e t U o x y ∧
      (x=e ∨ Links (Entries F) e x) := by
  obtain ⟨v,rv,c⟩ := redo_partner F r
  obtain ⟨U,u,q|q⟩ := (h e v).mp ⟨.inl rfl,rv,c⟩
  · exact ⟨U,e,v,u,q,.inl rfl⟩
  exact ⟨U,v,e,u,q,.inr ((zero_cell F r _ _).mp c)⟩

theorem pair_meets (r : ReturnsAt (Entries F) e f o)
    (q : PairAt (Entries F) e t U o x y) :
    Intersects (Links (Entries F)) e U x :=
  (unit_at r (surviving_contact F r q.1).1 (survives_unit r q.1).1).mp q.1

/- Keep one surviving right leg for every proposed left leg.
   The equality at offset o rules out two distinct nonzero meetings. -/
theorem pair_single (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (q : PairAt (Entries F) e t U o x y)
    (ax : x=e ∨ Links (Entries F) e x) :
    ∀ z, Intersects (Links (Entries F)) e U z → z=x := by
  intro z hz
  have a := (readout_iff F r).mp u
  have d := r.source.diagonal.tests
  have rz := Escape.run_radial d ((axis_run d).mp ((trace_iff d).mp a)) hz
  rcases r.spine.split rz with zero|nz
  · obtain rfl := r.spine.pin zero
    exact (origin_apart r a hz (pair_meets r q) ax).elim
  have v := pair_sound h u (x:=z) (y:=y) ⟨(unit_at r rz nz).mpr hz,q.2⟩
  have w := pair_sound h u q
  exact pin_column F r rz w.1 v.2.2 w.2.2

theorem pair_germ (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t) :
    GermInvariant (Entries F) e o := by
  obtain ⟨U,x,y,u,q,ax⟩ := pair_exists r h
  have d := r.source.diagonal.tests
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp u))
  exact (germ_iff r).mpr (Escape.source_one d run (pair_meets r q) (pair_single r h u q ax))

#print axioms PairAt
#print axioms Copies
#print axioms Extends
#print axioms Test
#print axioms pair_sound
#print axioms pair_exists
#print axioms pair_meets
#print axioms pair_single
#print axioms pair_germ
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
