import NativeTranslationAssoc

/-! One inverse at a neutral point suffices for a translation. Matching output rows allows every target name to occur. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable {T : X → X → X → Prop}

theorem four_cancel (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (inv : T e a o) (nk : ¬ Origin Q k) (l : T e x u) (r : T e y v)
    (eq : Same Q k u v) : Same Q k x y := by
  obtain ⟨w,t⟩ := h.total a e
  have ow := four_comm four ho h inv t
  obtain ⟨i,wx⟩ := h.total w x
  obtain ⟨j,wy⟩ := h.total w y
  obtain ⟨_,au⟩ := h.total a u
  obtain ⟨_,av⟩ := h.total a v
  have ix : Same Q k x i := h.compatible nk (fun z _ => ow z) ident (h.zero ho x).1 wx
  have jy : Same Q k y j := h.compatible nk (fun z _ => ow z) ident (h.zero ho y).1 wy
  have left := four_assoc four ho h t l wx au
  have right := four_assoc four ho h t r wy av
  exact link ix (link (fun z _ => left z)
    (link (h.compatible nk ident eq au av) (link (fun z _ => (right z).symm) (flip jy))))

theorem four_slide (four : Four Q) (ho : Origin Q o) (v : IntrinsicSum Q e a o)
    (nf : ¬ Origin Q f) (r : Same Q f o e) : ∃ M, Slide Q f M ∧ M o e := by
  obtain ⟨T,h,inv⟩ := v
  let M := fun x y => ∃ z, T e x z ∧ SameRow Q z y
  refine ⟨M,⟨⟨?_,?_,?_⟩,?_⟩,e,(h.zero ho e).2,fun _ => Iff.rfl⟩
  · intro x
    obtain ⟨z,t⟩ := h.total e x
    exact ⟨z,z,t,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,s⟩ := h.total a y
    obtain ⟨z,t⟩ := h.total e x
    have yz := four_assoc four ho h inv s (h.zero ho y).1 t
    exact ⟨x,z,t,fun w => (yz w).symm⟩
  · rintro k x y u v nk ⟨z,l,i⟩ ⟨w,t,j⟩
    have zi : Same Q k z u := fun a _ => i a
    have wj : Same Q k w v := fun a _ => j a
    exact ⟨fun s => link (flip zi) (link (h.compatible nk ident s l t) wj),
      fun s => four_cancel four ho h inv nk l t (link zi (link s (flip wj)))⟩
  · rintro x y ⟨_,s,i⟩
    exact link (h.compatible nf r ident (h.zero ho x).1 s) (fun w _ => i w)

#print axioms four_cancel
#print axioms four_slide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
