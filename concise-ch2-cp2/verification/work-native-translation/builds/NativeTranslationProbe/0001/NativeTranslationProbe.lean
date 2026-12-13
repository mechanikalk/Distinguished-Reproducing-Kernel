import NativeTranslationGap

/-! Project the unit column onto the pivot pencil. The displacement at
the original pair gives both a comparison and its witnessing dilation. -/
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

def Recognize (Q : X → X → Prop) (e : X) :=
  ∀ t a, Radial Q e t → Radial Q e a → SameProbes Q t e a e → t=a

def UnitColumn (Q : X → X → Prop) (e f : X) :=
  ∀ x, ∃ z, Recorded Q e f x e z

theorem recognize_spine (p : Spine Q e f o) : Recognize Q e :=
  fun _ _ rt ra => (probe_equal p (p.unit_pair rt) (p.unit_pair ra)).mp

theorem section_probe (u : UnitColumn Q e f) (x : X) :
    ∃ a, Radial Q e a ∧ SameProbes Q x e a e ∧ ∃ D, Dilation Q D ∧ D e a := by
  obtain ⟨_,_,_,⟨_,_,_,h,_⟩,_⟩ := u x
  obtain ⟨_,⟨a,_,g,⟨ra,D,_,d,da,_⟩,_⟩,_⟩ := h x e (fun _ _ => Iff.rfl)
  exact ⟨a,ra,g,D,d,da⟩

theorem section_dilation (r : Recognize Q e) (u : UnitColumn Q e f)
    (rt : Radial Q e t) : ∃ D, Dilation Q D ∧ D e t := by
  obtain ⟨a,ra,g,h⟩ := section_probe u t
  exact (r t a rt ra g).symm ▸ h

theorem section_read (ne : ¬ Origin Q e) (symm : ∀ x y, Q x y → Q y x)
    (r : Recognize Q e) (u : UnitColumn Q e f) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e a x := by
  obtain ⟨a,ra,g,_⟩ := section_probe u x
  refine ⟨a,ra,?_⟩
  intro t rt
  obtain ⟨D,d,dt⟩ := section_dilation r u rt
  constructor
  · intro h
    obtain ⟨w,dw,v⟩ := (g D d).mpr ⟨t,dt,h⟩
    have nx : ¬ Origin Q x := fun z => z _ v
    exact symm _ _ ((d.compatible nx ident dw dt x (.inl rfl)).mp (symm _ _ v))
  · intro h
    obtain ⟨w,dw,v⟩ := (g D d).mp ⟨t,dt,h⟩
    exact symm _ _ ((d.compatible ne ident dw dt a ra).mp (symm _ _ v))

#print axioms Recognize
#print axioms UnitColumn
#print axioms recognize_spine
#print axioms section_probe
#print axioms section_dilation
#print axioms section_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
