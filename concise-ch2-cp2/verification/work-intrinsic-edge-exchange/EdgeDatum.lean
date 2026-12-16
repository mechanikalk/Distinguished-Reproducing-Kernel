import EdgeVisible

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

namespace EdgeTest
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

def EdgeDatum (K : X → X → X → Prop) (e f o : X) :=
  Reports K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
  ∀ U, Script (Links K) e U → VisibleMotion (Redo K e U)

theorem persistence : EdgeDatum K e f o ↔ Driven.Persistent K e f o := by
  constructor
  · rintro ⟨h,t,g,u⟩
    have r := rebuild h g t
    exact Driven.solution_iff.mpr (all_from_motion r (old_focus r h) u)
  intro p
  obtain ⟨r,_,back⟩ := (Driven.criterion K).mp p
  have a := (prior_iff p.2.2.1).mpr ⟨p.1,p.2.1⟩
  exact ⟨a.1,a.2,p.2.2.1,fun U sc => visible_along (back U sc) (visible_mirror r sc)⟩

theorem criterion (K : X → X → X → Prop) :
    EdgeDatum K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
      ∀ U, Script (Links K) e U → Agree K (Redo K e U) :=
  persistence.trans (Driven.criterion K)

theorem feedback : EdgeDatum K e f o ↔ Driven.Feedback K e f o :=
  persistence.trans Driven.feedback_iff.symm

/- Every label-preserving swap has exactly the same graph after
   allowing an output to be replaced by a point with its row. -/
theorem swap_rows (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) (d : Transport K D) (ef : D e f) (fe : D f e) :
    ReflectsAt K e f x y ↔ ∃ z, D x z ∧ SameRow (Links K) z y := by
  have c := ((rebuild h g t).coupled_iff D).mpr d
  constructor
  · intro a
    obtain ⟨z,xz⟩ := d.1 x
    exact ⟨z,xz,patch_row h g t (reflect_pair c ef fe xz) a⟩
  rintro ⟨z,xz,row⟩ M N u v p eu fv
  obtain ⟨l,r⟩ := reflect_pair c ef fe xz M N u v p eu fv
  exact ⟨l.trans (row v),(row u).symm.trans r⟩

theorem exchange (p : EdgeDatum K e f o) :
    let B := ReflectsAt K e f
    Transport K B ∧ B e f ∧ B f e ∧
    (∀ D, Transport K D → D e f → D f e →
      ∀ x y, B x y ↔ ∃ z, D x z ∧ SameRow (Links K) z y) ∧
    ∀ x y, (∃ z, B x z ∧ B z y) ↔ SameRow (Links K) x y := by
  intro B
  obtain ⟨h,t,g,_⟩ := p
  have b := exchange_bridge h g t
  have a := mark_exchange b
  have tr := ((rebuild h g t).coupled_iff _).mp (coupled_reflection b)
  refine ⟨tr,a,reflect_symm a,fun _ d ef fe _ _ => swap_rows h g t d ef fe,?_⟩
  intro x y
  constructor
  · rintro ⟨z,xz,zy⟩
    exact patch_row h g t (reflect_symm xz) zy
  intro row
  obtain ⟨z,xz⟩ := b.left x
  exact ⟨z,xz,(swap_rows h g t tr a (reflect_symm a)).mpr ⟨x,reflect_symm xz,row⟩⟩

theorem return_twice (p : EdgeDatum K e f o) (a : ReflectsAt K e f x y)
    (b : ReflectsAt K e f y z) :
    (¬ x≠z) ∧ (Aligned (Links K) e x → x=z) := by
  have row := ((exchange p).2.2.2.2 x z).mp ⟨_,a,b⟩
  have r := ((EdgeTest.criterion K).mp p).1
  have g : PathEquation K e f o (JointStop K e f o) := r.2
  exact ⟨r.thin row,fun hx => (aligned_pin p.1 g hx row).symm⟩

#print axioms EdgeDatum
#print axioms persistence
#print axioms feedback
#print axioms criterion
#print axioms swap_rows
#print axioms exchange
#print axioms return_twice

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
