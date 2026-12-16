import CommonInput
import CommonCentre
import CommonHit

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

namespace Common
open EdgeTest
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

/- Without deciding P, restrict all comparisons except the origin
   pair. This gives a pointwise description even when there is no
   decision procedure for the existence of a limit. -/
def Restrict (K : X → X → X → Prop) (o : X) (P : Prop) (x y z : X) :=
  K x y z ∧ (x=o ∧ y=o ∨ P)

theorem response (r : ReturnsAt K e f o) (h : Focus K e o)
    (s : Script (Links K) e U) :
    Agree (Redo K e U) (Restrict K o (∃ z, Intersects (Links K) e U z)) := by
  intro x y z
  constructor
  · intro v
    have orig := redo_sound r (fun _ _ i j => ((script_hit r h s i).2 _ j).symm) v
    refine ⟨orig,?_⟩
    rcases nonzero_input r.spine x with zx|nx
    · rcases nonzero_input r.spine y with zy|ny
      · exact .inl ⟨r.spine.pin zx,r.spine.pin zy⟩
      exact .inr (redo_hit r v (.inr ny))
    exact .inr (redo_hit r v (.inl nx))
  rintro ⟨v,⟨rfl,rfl⟩|⟨w,hit⟩⟩
  · have eq := single r v (r.1.1 _)
    exact eq.symm ▸ centre r s
  obtain ⟨c,_,M,N,_,g,me,add⟩ := can_shift r (script_hit r h s hit).1
  obtain ⟨left,right⟩ := keep_pair g me add hit
  obtain ⟨a,ma⟩ := g.1.1 x
  obtain ⟨b,nb⟩ := g.2.1.1 y
  exact ⟨c,a,b,left x a ma,right y b nb,(g.2.2 ma nb z).1.mp v⟩

theorem simultaneous (r : ReturnsAt K e f o) (h : Focus K e o) :
    Agree (Shared K e) (Restrict K o
      (∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z)) := by
  intro x y z
  constructor
  · intro c
    obtain ⟨U,tr⟩ := ActionFrame.report_trace h
    have s : Script (Links K) e U := ⟨tr.1,tr.2.1⟩
    refine ⟨((response r h s x y z).mp (c U s)).1,?_⟩
    rcases nonzero_input r.spine x with zx|nx
    · rcases nonzero_input r.spine y with zy|ny
      · exact .inl ⟨r.spine.pin zx,r.spine.pin zy⟩
      exact .inr (fun _ u => redo_hit r (c _ u) (.inr ny))
    exact .inr (fun _ u => redo_hit r (c _ u) (.inl nx))
  rintro ⟨v,b⟩ U s
  exact (response r h s x y z).mpr ⟨v,b.imp_right (fun q => q U s)⟩

theorem stable_value (r : ReturnsAt K e f o) (n : ¬ ¬ K x y z) : K x y z := by
  obtain ⟨a,ra,v,one⟩ := ActionFrame.value r x y
  rcases axis_point_cases r.spine ra z with eq|no
  · exact eq.symm ▸ v
  exact (n (fun w => no (one z w))).elim

theorem fixed_iff {P : Prop} (r : ReturnsAt K e f o)
    (a : Agree L (Restrict K o P)) : Agree K L ↔ P := by
  constructor
  · intro h
    have v := (a o e e).mp ((h o e e).mp (r.1.1 e))
    exact v.2.resolve_left (fun z => r.spine.unit (z.2.symm ▸ r.spine.origin))
  intro p x y z
  exact ⟨fun k => (a x y z).mpr ⟨k,.inr p⟩,fun l => ((a x y z).mp l).1⟩

#print axioms Restrict
#print axioms response
#print axioms simultaneous
#print axioms stable_value
#print axioms fixed_iff

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
