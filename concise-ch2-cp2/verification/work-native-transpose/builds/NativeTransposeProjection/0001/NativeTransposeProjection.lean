import NativeTransposeChoices

/-! An input table is sampled only at constant rows and unordered occurrences of their index. Test the candidate generated from these contacts, with no comparison to the other input labels. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Extracts (K : X → X → X → Prop) (e f o : X) :=
  (∀ a b, ConstantRow K a b ↔ a=o ∧ b=e) ∧ SelfFrame (Touches K o) e f o

def Projects (K A : X → X → X → Prop) :=
  ∃ e f o, Extracts K e f o ∧ MotionGraph (Touches K o) e f o A

theorem Extracts.build (t : Extracts K e f o) :
    Reconstructs (Touches K o) e f o (MovementCell (Touches K o) e f o) :=
  direct_dual.mpr ⟨self_frame.mp t.2,movement_cell (self_frame.mp t.2).1.spine⟩

theorem Extracts.projects (t : Extracts K e f o) :
    Projects K A ↔ MotionGraph (Touches K o) e f o A := by
  refine ⟨?_,fun v => ⟨e,f,o,t,v⟩⟩
  rintro ⟨a,i,j,k,v⟩
  obtain ⟨rfl,rfl⟩ := (t.1 j a).mp ((k.1 _ _).mpr ⟨rfl,rfl⟩)
  exact (motion_channel t.build.motions.motion.marked).mpr
    ((motion_channel k.build.motions.motion.marked).mp v)

theorem SymmetryTest.extracts (w : SymmetryTest K e f o) : Extracts K e f o :=
  ⟨(symmetry_test.mp w).1.1.row,self_frame.mpr w.1.start⟩

theorem Reconstructs.projects (h : Reconstructs Q e f o K) :
    Projects K A ↔ MotionGraph Q e f o A := by
  have w := symmetry_test.mpr (transpose_model.mpr (h.under h.both.1))
  exact w.extracts.projects.trans (w.model.reads.symm.trans h.reads)

theorem project_return (t : Projects K A) : LiveReading A ∧ CellReturn A := by
  obtain ⟨_,_,_,h,v⟩ := t
  exact cells_fixed.mpr ⟨_,_,_,_,h.2,v⟩

#print axioms Extracts
#print axioms Projects
#print axioms Extracts.build
#print axioms Extracts.projects
#print axioms SymmetryTest.extracts
#print axioms Reconstructs.projects
#print axioms project_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
