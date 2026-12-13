import NativeTranslationDual

/-! A centred parallel reflects the origin. Conjugating a forward
shift with an observed zero by such a parallel gives a pivot motion. -/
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

variable (d : MotionCore Q e f o)
include d

theorem centred_pin (m : Generation.Parallel Q M) (mo : M o o) (mx : M x o) : x=o := by
  apply d.pin_origin
  intro k h
  have nk : ¬ Origin Q k := fun hk => hk x (d.symm x k h)
  exact d.origin k (((m.compare nk mo mx).mpr ident k (.inl rfl)).mpr h)

theorem zero_product (h : CentreMul Q e f o x y o) : x=o ∨ y=o := by
  rcases h.2 with ⟨z,_⟩|⟨_,m,mo,_,my⟩
  · exact .inl z
  exact .inr (centred_pin d m mo my)

theorem zero_shift_spine (ne : ¬ Origin Q e) (h : ShiftAdd Q e f o e x o) :
    Spine Q e f o := by
  obtain ⟨_,_,_,M,m,me,mx⟩ := h
  have g : Gap Q f o := ⟨e,ne,m.stays me⟩
  have ix := (d.gap_low g x).mpr (flip (m.stays mx))
  rcases ix with rfl|⟨N,n,no',nx⟩
  · exact (axis_live d g (m.keep ne ident mx me)).elim
  obtain ⟨b,nb⟩ := n.onto e
  have live : ¬ Origin Q b := by
    intro hb
    obtain rfl := d.pin_origin hb
    exact axis_live d g ((n.compare ne no' nb).mp ident)
  have v : PivotMove Q e f o b (Via N M) :=
    ⟨along_via n (d.gap_high g) m,⟨x,o,nx,mx,no'⟩,⟨o,e,no',me,nb⟩,live⟩
  exact v.spine d

#print axioms centred_pin
#print axioms zero_product
#print axioms zero_shift_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
