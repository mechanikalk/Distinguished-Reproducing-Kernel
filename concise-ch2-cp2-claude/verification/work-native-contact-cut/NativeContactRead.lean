import NativeContactCut

/-! Quantify all geometric presentations of the cut. Agreement is pointwise, with no chosen coordinates, endpoint constants or direction. -/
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

def CutFrame (A : X → X → X → Prop) (r s : X) (P : X → X → Prop) (e f o : X) :=
  Equivalent (Cut A r s) P ∧ CutUnit A r s e ∧ FactorGeometry P e f o

def CutRead (A : X → X → X → Prop) (r s : X)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ P e f o, CutFrame A r s P e f o ∧ op P e f o x y z

def CutInverse (A : X → X → X → Prop) (r s x y : X) :=
  ∃ P e f o, CutFrame A r s P e f o ∧ FactorTimes P e f o x y e

def CutOpposite (A : X → X → X → Prop) (r s x y q t : X) :=
  ∃ P e f o, CutFrame A r s P e f o ∧ OppositeMeasure P e f o x y q t

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A) (hc : Q r s)
include h hv hc

theorem cut_frame : CutFrame A r s Q e f o :=
  ⟨contact_cut h hv hc,((cut_marks h hv hc _).1).mpr rfl,h⟩

theorem cut_pinned (g : CutFrame A r s P b i j) : Equivalent P Q ∧ b=e ∧ j=o := by
  have bq := contact_cut h hv hc
  have eq : Equivalent P Q := fun x y => (g.1 x y).symm.trans (bq x y)
  exact ⟨eq,((cut_marks h hv hc _).1).mp g.2.1,h.spine.pin ((eq.origin _).mp g.2.2.spine.origin)⟩

theorem cut_read (op : (X → X → Prop) → X → X → X → X → X → X → Prop)
    (val : (X → X → Prop) → X → X → X → X → Prop)
    (m : ∀ {P : X → X → Prop} {b i j}, FactorGeometry P b i j → Agree (op P b i j) (val P b))
    (u : ∀ {P : X → X → Prop}, Equivalent P Q → Agree (val P e) (val Q e)) :
    Agree (CutRead A r s op) (op Q e f o) := by
  intro x y z
  refine ⟨?_,fun t => ⟨_,_,_,_,cut_frame h hv hc,t⟩⟩
  rintro ⟨_,_,_,_,k,t⟩
  obtain ⟨eq,rfl,_⟩ := cut_pinned h hv hc k
  exact (m h x y z).mpr ((u eq x y z).mp ((m k.2.2 x y z).mp t))

theorem cut_opposite (x y q t : X) :
    CutOpposite A r s x y q t ↔ OppositeMeasure Q e f o x y q t := by
  refine ⟨?_,fun w => ⟨_,_,_,_,cut_frame h hv hc,w⟩⟩
  rintro ⟨_,_,_,_,k,w⟩
  obtain ⟨eq,rfl,_⟩ := cut_pinned h hv hc k
  exact (h.arithmetic.opposite _ _ _ _).mpr
    ((eq.metric _ false _ _ _ _).mp ((k.2.2.arithmetic.opposite _ _ _ _).mp w))

#print axioms CutFrame
#print axioms CutRead
#print axioms CutInverse
#print axioms CutOpposite
#print axioms cut_frame
#print axioms cut_pinned
#print axioms cut_read
#print axioms cut_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
