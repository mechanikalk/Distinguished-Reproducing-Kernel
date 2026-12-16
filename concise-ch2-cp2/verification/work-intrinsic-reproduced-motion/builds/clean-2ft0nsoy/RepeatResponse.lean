import RepeatApart
import RepeatOffset
import RepeatLocal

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


open Common (Shared Restrict)

theorem has_script (h : Reports K e o) : ∃ U, Script (Links K) e U := by
  obtain ⟨_,_,_,_,_,U,s,_⟩ := h e
  exact ⟨U,s⟩

theorem regular (r : ReturnsAt K e f o) (h : Reports K e o) : GermInvariant K e o := by
  obtain ⟨U,a,s,l,pin⟩ := pin_unit r h
  exact Repeat.pinned_germ r s l pin

theorem script_hit (r : ReturnsAt K e f o) (h : Reports K e o)
    (s : Driven.Script (Links K) e U) (hit : Intersects (Links K) e U x) :
    Radial (Links K) e x ∧ ∀ y, Intersects (Links K) e U y → y=x := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  obtain ⟨⟨_,gj,pr⟩,fast,eq⟩ := Driven.script_lift d s
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨rad,one⟩ := Common.flag_hit (flag_tests d) m sep gj pr fast ((eq u).mpr hit)
  refine ⟨(l.radial_iff (k:=east p) (.inl rfl) u).mp rad,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := l.onto y
  exact congrArg Flag.point (one v ((eq v).mpr hy))

theorem response (r : ReturnsAt K e f o) (h : Reports K e o)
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
    exact eq.symm ▸ Common.centre r s
  obtain ⟨c,_,M,N,_,g,me,add⟩ := can_shift r (script_hit r h s hit).1
  obtain ⟨left,right⟩ := keep_pair g me add hit
  obtain ⟨a,ma⟩ := g.1.1 x
  obtain ⟨b,nb⟩ := g.2.1.1 y
  exact ⟨c,a,b,left x a ma,right y b nb,(g.2.2 ma nb z).1.mp v⟩

theorem simultaneous (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree (Common.Shared K e) (Restrict K o
      (∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z)) := by
  intro x y z
  constructor
  · intro c
    obtain ⟨U,s⟩ := has_script h
    refine ⟨((response r h s x y z).mp (c U s)).1,?_⟩
    rcases nonzero_input r.spine x with zx|nx
    · rcases nonzero_input r.spine y with zy|ny
      · exact .inl ⟨r.spine.pin zx,r.spine.pin zy⟩
      exact .inr (fun _ u => redo_hit r (c _ u) (.inr ny))
    exact .inr (fun _ u => redo_hit r (c _ u) (.inl nx))
  rintro ⟨v,b⟩ U s
  exact (response r h s x y z).mpr ⟨v,b.imp_right (fun q => q U s)⟩

#print axioms has_script
#print axioms regular
#print axioms script_hit
#print axioms response
#print axioms simultaneous

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
