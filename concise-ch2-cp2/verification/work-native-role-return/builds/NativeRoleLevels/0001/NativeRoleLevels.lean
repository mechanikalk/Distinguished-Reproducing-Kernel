import NativeRoleExistence
import NativeRoleArithmetic
import NativeRoleTwin

/-! The possible incidence structures and the remaining conditions on accepted proof levels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem role_source : (∃ K, Alternative Q K e f o) ↔ SharedEdge Q e f o :=
  alternatives_exist.trans single_contact_iff.symm

theorem role_solution_iff : (∃ K, Founded K e f o ∧ Equivalent Q (KernelEdges K)) ↔
    ∃ L, Alternative Q L e f o :=
  (exists_congr fun _ => and_congr (founded_iff.trans reproduces_iff.symm) Iff.rfl).trans
    (shared_iff.symm.trans role_source.symm)

theorem role_support_levels : SupportedWhole Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o K, Alternative Q K e f o) ∧ PhaseImage Q e i ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Settled Q e :=
  shared_representative_levels.trans (and_congr (exists_congr fun _ => role_source.symm) Iff.rfl)

theorem role_support_exists : (∃ j, SupportedWhole Q e f j ∧ Direction.Sweep Q e) ↔
    (∃ o K, Alternative Q K e f o) ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Settled Q e :=
  shared_representative_exists.trans (and_congr (exists_congr fun _ => role_source.symm) Iff.rfl)

#print axioms role_source
#print axioms role_solution_iff
#print axioms role_support_levels
#print axioms role_support_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
