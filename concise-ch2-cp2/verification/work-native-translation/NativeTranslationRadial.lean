import NativeTranslationLive

/-! Adding the same inverse separates any image from the pivot. Only the pivot comparison must cancel. -/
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


theorem images_radial (d : MotionCore Q e f o) (g₀ : Gap Q f o) (t : ProbeSum Q A)
    (a : ImagePoint Q e o b) (inv : A e b o)
    (cancel : ∀ {x y u v}, A x b u → A y b v → Same Q e u v → Same Q e x y)
    (i : ImagePoint Q e o z) : Radial Q e z := by
  obtain ⟨v,h⟩ := t.total z b
  have iv := (d.gap_low g₀ v).mpr
    (t.compatible (d.gap_high g₀) ((d.gap_low g₀ z).mp i) ((d.gap_low g₀ b).mp a)
      (t.zero d.origin o).1 h)
  rcases iv with vo|⟨_,m,mo,mv⟩
  · subst v
    exact .inl (d.gap_unique g₀ (image_self Q e o) i (cancel inv h ident))
  right
  rintro ⟨k,l,r⟩
  have nk : ¬ Origin Q k := fun u => u e (d.symm _ _ l)
  have same : Same Q k e z := by
    intro w rw
    exact ⟨fun g => (rw.resolve_right (fun miss => miss ⟨e,d.symm _ _ l,d.symm _ _ g⟩)) ▸ r,
      fun g => (rw.resolve_right (fun miss => miss ⟨z,d.symm _ _ r,d.symm _ _ g⟩)) ▸ l⟩
  have stop := (m.compare nk mo mv).mpr (t.compatible nk same ident inv h)
  exact d.origin k ((stop k (.inl rfl)).mpr l)

theorem inverse_image (d : MotionCore Q e f o) (g₀ : Gap Q f o) (t : ProbeSum Q A)
    (inv : A e b o) : ImagePoint Q e o b :=
  (d.gap_low g₀ b).mpr (t.compatible (d.gap_high g₀) (flip (d.gap_axis g₀)) ident
    inv (t.zero d.origin b).1)

#print axioms images_radial
#print axioms inverse_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
