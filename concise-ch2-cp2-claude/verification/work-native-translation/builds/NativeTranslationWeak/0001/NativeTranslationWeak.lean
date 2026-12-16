import NativeTranslationAddition

/-! A single comparison-compatible motion taking the pivot to the origin and the origin to an active point. Its two auxiliary motions come from conjugating by centered parallels. -/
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

def PivotMove (Q : X → X → Prop) (e f o a : X) (M : X → X → Prop) :=
  AlongPencil Q f M ∧ M e o ∧ M o a ∧ ¬ Origin Q a

theorem along_via (n : Generation.Parallel Q N) (nf : ¬ Origin Q f)
    (m : AlongPencil Q f M) : AlongPencil Q f (Via N M) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,v⟩ := n.total x
    obtain ⟨b,u⟩ := m.total a
    obtain ⟨_,w⟩ := n.onto b
    exact ⟨_,_,_,v,u,w⟩
  · rintro _ _ _ _ _ nk s ⟨_,_,l,r,t⟩ ⟨_,_,a,b,c⟩
    exact (n.compare nk t c).mpr (m.keep nk ((n.compare nk l a).mp s) r b)
  rintro _ _ ⟨_,_,l,r,t⟩
  exact (n.compare nf l t).mpr (m.stays r)

variable (d : MotionCore Q e f o) (v : PivotMove Q e f o a M)
include d v

omit d in
theorem PivotMove.gap : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩

theorem PivotMove.wings :
    (∃ N, AlongPencil Q f N ∧ N o e) ∧ (∃ N, AlongPencil Q f N ∧ N a o) := by
  have g : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩
  have i := (d.gap_low g a).mpr (v.1.stays v.2.2.1)
  obtain ⟨_,n,no',na⟩ := image_pair (d.gap_unit g) v.2.2.2 d.origin (image_self Q e o) i
  exact ⟨⟨_,along_via n (d.gap_high g) v.1,o,a,no',v.2.2.1,na⟩,
    ⟨_,along_via (parallel_reverse n) (d.gap_high g) v.1,e,o,na,v.2.1,no'⟩⟩

theorem PivotMove.skew : ∃ x, SkewPoint Q e f o x := by
  have g : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩
  obtain ⟨x,t⟩ := v.1.total f
  have l := v.1.keep (d.gap_unit g) (vertical_zero d g) v.2.2.1 t
  refine ⟨x,fun s => v.2.2.2 ?_,fun b => upright_live d g (link b (flip (v.1.stays t)))⟩
  have i := (d.gap_low g a).mpr (v.1.stays v.2.2.1)
  exact (d.gap_unique g (.inl rfl) i (link s (flip l))) ▸ d.origin

#print axioms PivotMove
#print axioms along_via
#print axioms PivotMove.gap
#print axioms PivotMove.wings
#print axioms PivotMove.skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
