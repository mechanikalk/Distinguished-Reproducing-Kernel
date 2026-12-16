import NativePencilUnits
import NativePencilRecover

/-! Both measurement graphs give arithmetic and reproduce all the input labels. The statement only uses relations on points. -/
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

def PencilOutput (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  let S := Returned Q e f o
  let R := PencilResidual Q e f o
  (∀ x y, AxisValue Q e (S x y) ∧ AxisValue Q e (R x y)) ∧
  ∀ L, PencilMeasure Q e f o L →
    Equivalent (Detected L) Q ∧ Agree (Reconstruction L) K ∧ TableDrawings L ∧
    DrawIdentities L e o ∧ DrawTruth L e o ∧
    ∀ x y s q, S x y s → R x y q → DrawRead L DrawAdd s q e

theorem pencil_output (g : PencilFixed K e f o) (eq : Equivalent Q (KernelEdges K))
    (d : DualTests Q e f o) : PencilOutput Q K e f o := by
  obtain ⟨_,_,values⟩ := pencil_values d
  refine ⟨fun x y => ⟨(values x y).1,(values x y).2.1⟩,?_⟩
  intro L v
  refine ⟨(pencil_detect d v).contact,reconstruct_table g eq d v,table_drawings d v,
    draw_identities d v,draw_truth d v,?_⟩
  intro x y s q r l
  have p := d.1.geometry.spine
  have h := (values x y).2.2 s q r l
  have ar := (measured_iff.mpr d).arithmetic
  exact ((matches_drawings d v).add s q e).mpr ((ar.plus s q e).mpr
    ((p.incidence.projective_plus p.moves s q e).mp ((drawn_add p s q e).mp h)))

theorem PencilFixed.arithmetic (g : PencilFixed K e f o) :
    PencilOutput (Participation K) K e f o :=
  pencil_output g g.founded.fixed.edges g.founded.fixed.tests

theorem PencilFixed.core (g : PencilFixed K e f o) :
    Agree K (PencilCore (Participation K) e f o) :=
  fun x y z => (g.necessary x y z).trans
    (pencil_core_iff (pencil_candidate_exists.mpr g.founded.fixed.tests) x y z).symm

theorem pencil_core_output (v : ∃ L, PencilCandidate Q L e f o) :
    PencilOutput Q (PencilCore Q e f o) e f o :=
  pencil_output (pencil_core_fixed v).1 (pencil_core_fixed v).2.1 (pencil_candidate_exists.mp v)

theorem pencil_only (g : PencilFixed K e f o) :
    let Q := Participation K
    Agree (Returned Q e f o) (Projective.spread Q e true) ∧
    Agree (PencilResidual Q e f o) (Projective.quadrance Q e true) ∧
    ∀ L, PencilMeasure Q e f o L → MatchesDrawings Q e f o L := by
  have d := g.founded.fixed.tests
  exact ⟨(pencil_values d).1,(pencil_values d).2.1,fun _ => matches_drawings d⟩

#print axioms PencilOutput
#print axioms pencil_output
#print axioms PencilFixed.arithmetic
#print axioms PencilFixed.core
#print axioms pencil_core_output
#print axioms pencil_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
