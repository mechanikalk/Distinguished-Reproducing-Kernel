import NativePencilCandidates
import NativePencilMeasure

/-! Use admissible transverse marks internally. They all give the same table, recovered from either unmarked measurement. -/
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

def Reconstruction (L : X → X → X → Prop) (x y z : X) :=
  ∃ a b c, TableOne L a ∧ TableCentre L b ∧ (∃ T, PencilCandidate (Detected L) T a c b) ∧
    PencilCore (Detected L) a c b x y z

theorem pencil_core_fixed (w : ∃ L, PencilCandidate Q L e f o) :
    let K := PencilCore Q e f o
    PencilFixed K e f o ∧ Equivalent Q (KernelEdges K) ∧ PencilCandidate Q K e f o := by
  have d := pencil_candidate_exists.mp w
  have eq : Agree (PencilCore Q e f o) (Renew Q e f o) :=
    fun x y z => (pencil_core_iff w x y z).trans (necessary_renew d x y z)
  have u := survey_change (renew_output d).1 (fun x y z => (eq x y z).symm)
  have k := u.near.datum ((renew_fixed u).mp eq)
  have g := role_fixed_iff.mpr k
  exact ⟨pencil_datum.mpr k,u.near.edges,
    pencil_candidate_iff.mpr (irredundant_iff.mpr (minimal_role_iff.mpr ⟨g,u.near.edges⟩)).1⟩

theorem core_from_incidence (w : ∃ T, PencilCandidate P T e i j)
    (g : PencilFixed K e f o) (eq : Equivalent P (KernelEdges K)) :
    Agree (PencilCore P e i j) K := by
  obtain ⟨k,r,_⟩ := pencil_core_fixed w
  exact (feedback_unique (role_feedback.mp k.founded.fixed) (role_feedback.mp g.founded.fixed)
    (fun x y => (r x y).symm.trans (eq x y))).2

theorem reconstruct_table (g : PencilFixed K e f o) (eq : Equivalent Q (KernelEdges K))
    (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) : Agree (Reconstruction L) K := by
  have h := pencil_detect d v
  have edge : Equivalent (Detected L) (KernelEdges K) :=
    fun x y => (h.contact x y).trans (eq x y)
  have w := pencil_candidate_exists.mpr (move_tests d (P:=Detected L) (fun x y => (h.contact x y).symm))
  intro x y z
  constructor
  · rintro ⟨a,b,c,u,_,j,k⟩
    obtain rfl := (h.unit a).mp u
    exact (core_from_incidence j g edge x y z).mp k
  intro l
  exact ⟨e,o,f,(h.unit e).mpr rfl,(h.zero o).mpr rfl,w,(core_from_incidence w g edge x y z).mpr l⟩

theorem PencilFixed.reconstruct (g : PencilFixed K e f o) (v : PencilMeasure (Participation K) e f o L) :
    Agree (Reconstruction L) K :=
  reconstruct_table g g.founded.fixed.edges g.founded.fixed.tests v

theorem common_measure {B : X → X → X → Prop} (g : PencilFixed K e f o) (r : PencilFixed B a i j)
    (v : PencilMeasure (Participation K) e f o L) (u : PencilMeasure (Participation B) a i j L) :
    Agree K B := fun x y z => (g.reconstruct v x y z).symm.trans (r.reconstruct u x y z)

#print axioms Reconstruction
#print axioms pencil_core_fixed
#print axioms core_from_incidence
#print axioms reconstruct_table
#print axioms PencilFixed.reconstruct
#print axioms common_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
