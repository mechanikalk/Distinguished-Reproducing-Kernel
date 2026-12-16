import NativeHomogeneousFold

/-! Two panels advance together, starting at the unit in both positions. -/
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


def PanelTrack (Q : X → X → Prop) (e f o b h z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ x y u v, P x y → PanelMove Q e f o x b u e → PanelMove Q e f o y h v e → P u v) →
    P z t

variable {h : X}

theorem PanelTrack.start : PanelTrack Q e f o b h e e := fun _ init _ => init

theorem PanelTrack.step (r : PanelTrack Q e f o b h x y)
    (m : PanelMove Q e f o x b z e) (n : PanelMove Q e f o y h t e) :
    PanelTrack Q e f o b h z t :=
  fun P init step => step _ _ _ _ (r P init step) m n

theorem PanelTrack.last (r : PanelTrack Q e f o b h z t) :
    z=e ∧ t=e ∨ ∃ x y, PanelTrack Q e f o b h x y ∧
      PanelMove Q e f o x b z e ∧ PanelMove Q e f o y h t e := by
  let Last := fun u v => u=e ∧ v=e ∨ ∃ x y, PanelTrack Q e f o b h x y ∧
    PanelMove Q e f o x b u e ∧ PanelMove Q e f o y h v e
  suffices g : PanelTrack Q e f o b h z t ∧ Last z t from g.2
  exact r (fun u v => PanelTrack Q e f o b h u v ∧ Last u v)
    ⟨.start,.inl ⟨rfl,rfl⟩⟩ (fun _ _ _ _ g m n => ⟨g.1.step m n,.inr ⟨_,_,g.1,m,n⟩⟩)

#print axioms PanelTrack
#print axioms PanelTrack.start
#print axioms PanelTrack.step
#print axioms PanelTrack.last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
