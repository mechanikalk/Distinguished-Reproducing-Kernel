import NativeAreaTest
import NativeAreaOdd

/-! At a fixed input of the reflection every output must vanish. Elsewhere a single observation determines all labels on both fibres. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

variable {sign : Bool}

theorem pole_forced (clean : ¬ Q e e) (sym : Reflects Q e f K sign)
    (a : Projective.form Q e sign x y h) (zero : Origin Q h) (val : K x y z) : Origin Q z := by
  have opp : Opposite Q e f h h := ⟨h,zero,p.moves.plus_zero (zero_axis zero) zero⟩
  exact odd_fixed p clean (sym _ _ _ _ _ _ _ _ a a opp val val)

theorem mirror_read (sym : Reflects Q e f K sign)
    (a : Projective.form Q e sign x y h) (b : Projective.form Q e sign u v t)
    (opp : Opposite Q e f h t) (val : K x y z) (entry : K u v w)
    (known : Dual Q e sign x y z) : Dual Q e sign u v w := by
  obtain ⟨_,_,d,_⟩ := p.dual_value sign u v
  have eq := mirror_value p (dual_odd p a b opp known d) (sym _ _ _ _ _ _ _ _ a b opp val entry)
  exact eq ▸ d

theorem survey_sound (clean : ¬ Q e e) (test : Survey Q e f K sign)
    (val : K x y z) : Dual Q e sign x y z := by
  obtain ⟨all,sym,seen⟩ := test
  obtain ⟨h,hx⟩ := p.moves.signed_exists p.reflection p.projection sign x y
  have a := (p.form_iff _ _ _ _).mpr hx
  have rh := PencilMoves.signed_axis hx
  rcases p.moves.origin_split p.reflection rh with zero|nz
  · obtain ⟨_,_,d,_⟩ := p.dual_value sign x y
    have dz := pole_forced p clean (K:=Dual Q e sign)
      (fun _ _ _ _ _ _ _ _ => dual_odd p) a zero d
    exact p.moves.zero_unique dz (pole_forced p clean sym a zero val) ▸ d
  obtain ⟨u,v,t,w,b,match',entry,k⟩ := seen h rh nz
  have known := finite_sound p k
  rcases match' with rfl|opp
  · obtain ⟨d,_,c,opp⟩ := mirror_form p sign rh
    obtain ⟨_,mid⟩ := all d e
    exact mirror_read p sym c a (mirror_reverse p opp) mid val
      (mirror_read p sym b c opp entry mid known)
  · exact mirror_read p sym b a (mirror_reverse p opp) entry val known

#print axioms pole_forced
#print axioms mirror_read
#print axioms survey_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
