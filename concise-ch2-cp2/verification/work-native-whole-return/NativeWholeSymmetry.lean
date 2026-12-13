import NativeWholeShift
import NativeWholePoly
import NativeWholeProbes
import NativeWholeAction

/-! Transport preserving the full table is determined already by the incidence probes, for every candidate exponent. -/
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

theorem SurveyInput.scalar (g : SurveyInput Q K e f o) (d : Transport K D)
    (de : D e e) (r : Radial Q e x) (m : D x y) : x=y :=
  shift_axis g d de (fun _ _ _ => power_separation g.near.spine g.near.anchor g.near.abelian) r m

theorem SurveyInput.symmetries (g : SurveyInput Q K e f o) (D : X → X → Prop) :
    Transport K D ↔ ProbeSymmetry Q D := by
  have n := g.near
  have p := n.spine
  have a := n.anchor
  have lift {M : X → X → Prop} (k : ProbeSymmetry Q M) : Transport K M :=
    ⟨k.1,k.2.1,fun l r => n.2.2.1 _ _ _ _ (k.2.2 l r)⟩
  refine ⟨fun d => ?_,lift⟩
  obtain ⟨v,dv⟩ := d.1 e
  have nv := (g.orbit v).mp ⟨_,d,dv⟩
  obtain ⟨M,b,mv⟩ := normal_probe p a n.abelian nv
  have k := lift b
  have inv : Transport K (Reverse M) :=
    ⟨k.2.1,k.1,fun l r z => (k.2.2 l r z).symm⟩
  have stab := shift_action g (label_chain d inv) ⟨v,dv,mv⟩
    (fun _ _ _ => power_separation p a n.abelian)
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u w xu yw
  obtain ⟨i,iu⟩ := b.2.1 u
  obtain ⟨j,jw⟩ := b.2.1 w
  have first := stab.2.2 (x:=x) (y:=y) (u:=i) (v:=j) ⟨u,xu,iu⟩ ⟨w,yw,jw⟩
  exact fun H h => (first H h).trans (b.2.2 iu jw H h)

theorem index_symmetries (g : DualTests Q e f o) (m : SuccessorPoint Q e j)
    (n : SuccessorPoint Q e k) (D : X → X → Prop) :
    Transport (AtIndex Q e f o j) D ↔ Transport (AtIndex Q e f o k) D :=
  ((at_index g m).symmetries D).trans ((at_index g n).symmetries D).symm

theorem candidate_label_group (g : SurveyInput Q K e f o) (d : SurveyInput Q L e f o)
    (D : X → X → Prop) : Transport K D ↔ Transport L D :=
  (g.symmetries D).trans (d.symmetries D).symm

#print axioms SurveyInput.scalar
#print axioms SurveyInput.symmetries
#print axioms index_symmetries
#print axioms candidate_label_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
