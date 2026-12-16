import NativeHomogeneousStop
import NativeHomogeneousTrackBase
import NativeHomogeneousOrbit
import NativeHomogeneousLoose

/-! No number of copies is prescribed here. The admissible endpoints are the positively reached points that return to the unit through the two geometric spreads. A label must work at every admissible endpoint. -/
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

variable {M N D : X → X → Prop}

variable {h : X}

def AdmissibleEnd (Q : X → X → Prop) (e f o h t : X) :=
  TransferStop Q e f o t ∧
    ∃ j, PanelTrack Q e f o h h j j ∧ PanelMove Q e f o j h t e

def AllEnds (Q : X → X → Prop) (e f o b h z : X) :=
  Radial Q e z ∧ ∀ t, AdmissibleEnd Q e f o h t → PanelTrack Q e f o b h z t

def GeometricOutput (Q : X → X → Prop) (e f o x z : X) :=
  ∃ M b h, AlongPencil Q f M ∧ M o e ∧ M x b ∧ M e h ∧ AllEnds Q e f o b h z

def GeometricReturn (Q : X → X → Prop) (e f o : X) :=
  ∀ x z, Radial Q e x → GeometricOutput Q e f o x o → GeometricOutput Q e f o o z → Q x z

theorem allLoops (r : PanelMove Q e f o e e z e) (stay : PanelMove Q e f o e e e e) :
    AllEnds Q e f o e h z := by
  obtain ⟨_,_,_,_,_,_,g,_⟩ := id r
  refine ⟨g.1,?_⟩
  rintro _ ⟨_,_,track,step⟩
  have prev := track (fun _ y => PanelTrack Q e f o e h e y) .start
    (fun _ _ _ _ v _ tick => v.step stay tick)
  exact prev.step r step

theorem allZero (p : Spine Q e f o) : AllEnds Q e f o o h o := by
  have ro := zero_axis (e:=e) p.origin
  have re : Radial Q e e := .inl rfl
  refine ⟨ro,?_⟩
  rintro _ ⟨_,_,track,step⟩
  let R := fun (_ : X) y => ∃ x, Radial Q e x ∧ PanelTrack Q e f o o h x y
  have flat {x} (rx : Radial Q e x) := panel_flat p rx ro ro re (.inr rfl) (.inl rfl)
  obtain ⟨_,rx,v⟩ := track R ⟨_,re,.start⟩
    (fun _ _ _ _ ⟨_,rw,v⟩ _ tick => ⟨_,ro,v.step (flat rw) tick⟩)
  exact v.step (flat rx) step

#print axioms AdmissibleEnd
#print axioms AllEnds
#print axioms GeometricOutput
#print axioms GeometricReturn
#print axioms allLoops
#print axioms allZero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
