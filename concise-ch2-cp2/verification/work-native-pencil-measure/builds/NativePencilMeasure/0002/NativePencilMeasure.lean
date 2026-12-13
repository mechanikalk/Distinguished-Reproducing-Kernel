import NativePencilAxis

/-! The unit returns along the two projections. A single shift onto the unit gives the complementary measurement. -/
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

def PencilResidual (Q : X → X → Prop) (e f o x y q : X) :=
  ∃ s, Returned Q e f o x y s ∧ Radial Q e q ∧ PointShift Q o s q e

def PencilMeasure (Q : X → X → Prop) (e f o : X) (L : X → X → X → Prop) :=
  Agree L (Returned Q e f o) ∨ Agree L (PencilResidual Q e f o)

theorem pencil_residual (p : Spine Q e f o) :
    Agree (PencilResidual Q e f o) (Residual Q e f o) :=
  fun _ _ q => exists_congr fun s => and_congr Iff.rfl (and_congr Iff.rfl (point_shift p s q e))

theorem pencil_measure (p : Spine Q e f o) :
    PencilMeasure Q e f o L ↔ ProjectionTable Q e f o L :=
  ⟨fun g => g.imp id fun h x y z => (h x y z).trans (pencil_residual p x y z),
   fun g => g.imp id fun h x y z => (h x y z).trans (pencil_residual p x y z).symm⟩

theorem pencil_detect (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    AntipodeArithmetic L Q e f o := by
  have h := d.1.geometry
  have c : Abelian Q e f := (dilation_abelian h.spine h.anchor).mp d.2
  exact antipode_decoder h ((shear_graph h.spine h.anchor c).mp
    ((projection_table h.spine h.anchor c).mp ((pencil_measure h.spine).mp v)))

theorem pencil_reading (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    Spine (Detected L) e f o :=
  (move_tests d (P:=Detected L) (fun x y => ((pencil_detect d v).contact x y).symm)).1.geometry.spine

theorem pencil_values (d : DualTests Q e f o) :
    Agree (Returned Q e f o) (Projective.spread Q e true) ∧
    Agree (PencilResidual Q e f o) (Projective.quadrance Q e true) ∧
    ∀ x y, AxisValue Q e (Returned Q e f o x y) ∧ AxisValue Q e (PencilResidual Q e f o x y) ∧
      ∀ s q, Returned Q e f o x y s → PencilResidual Q e f o x y q → DrawAdd Q e o s q e := by
  have p := d.1.geometry.spine
  have g := projected_laws d (K:=Renew Q e f o) (fun _ _ _ => Iff.rfl)
  obtain ⟨a,b,ar,_,_,_,_,_,_,vals⟩ := g
  have eq := pencil_residual p
  refine ⟨a,fun x y q => (eq x y q).trans (b x y q),?_⟩
  intro x y
  obtain ⟨sv,⟨q,r,k,one⟩,sum⟩ := vals x y
  refine ⟨sv,⟨q,r,(eq x y q).mpr k,fun t l => one t ((eq x y t).mp l)⟩,?_⟩
  intro s t m l
  exact (drawn_add p s t e).mpr ((p.incidence.projective_plus p.moves s t e).mpr
    ((ar.plus s t e).mp (sum s t m ((eq x y t).mp l)).1))

#print axioms PencilResidual
#print axioms PencilMeasure
#print axioms pencil_residual
#print axioms pencil_measure
#print axioms pencil_detect
#print axioms pencil_reading
#print axioms pencil_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
