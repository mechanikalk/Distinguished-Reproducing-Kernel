import NativeIntrinsicTestRay

/-! Align an incidence correspondence at the unit by a change of orthogonal axes. The change preserves both projective measurements wherever they are defined. -/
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

theorem form_bridge (p : Spine Q e f o) (anc : Anchor Q e)
    (d : Transport (Projective.form Q e true) S) : Bridge Q Q S := by
  have eq := form_contact_equiv p anc (K:=Projective.form Q e true) (fun _ _ _ => Iff.rfl)
  have t := Transport.touches d o
  exact ⟨d.1,d.2.1,fun l r => (eq _ _).trans ((t.edge l r).trans (eq _ _).symm)⟩

theorem axes_align (h : FactorGeometry Q e f o) (d : Bridge Q Q D) :
    ∃ S, Transport (Projective.form Q e true) S ∧ Bridge Q Q (Chain D S) ∧ Chain D S e e := by
  obtain ⟨u,du⟩ := d.left e
  obtain ⟨v,dv⟩ := d.left f
  have p := h.spine
  have s := axes_transport p h.anchor d du dv
  obtain ⟨uu,_,uv⟩ := axes_norm p d du dv h.anchor
  exact ⟨_,s,bridge_chain d (form_bridge p h.anchor s),u,du,e,o,uu,uv,p.row_zero (.inl rfl)⟩

theorem axes_form (p : Spine Q e f o) (d : Transport (Projective.form Q e true) S)
    (l : S x u) (r : S y v) (sign : Bool) (z : X) :
    Projective.form Q e sign x y z ↔ Projective.form Q e sign u v z := by
  obtain ⟨w,_,⟨a,k,ad⟩,_⟩ := form_value p true x y
  obtain ⟨b,m,bd⟩ := (d.2.2 l r w).mp ⟨_,k,ad⟩
  have add := p.incidence.projective_plus p.moves
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((add _ _ _).mp ad) ((add _ _ _).mp bd)
  refine exists_congr fun _ => and_congr ?_ Iff.rfl
  exact ⟨fun h => pair_unique p k h ▸ m,fun h => pair_unique p m h ▸ k⟩

theorem axes_metric (p : Spine Q e f o) (d : Transport (Projective.form Q e true) S)
    (l : S x u) (r : S y v) (sign : Bool) (q t : X) :
    metric Q e sign x y q t ↔ metric Q e sign u v q t := by
  refine exists_congr fun _ => and_congr ?_ (exists_congr fun _ => and_congr Iff.rfl
    (exists_congr fun _ => and_congr (axes_form p d l r sign _) Iff.rfl))
  exact exists_congr fun _ => and_congr (axes_form p d l l sign _)
    (exists_congr fun _ => and_congr (axes_form p d r r sign _) Iff.rfl)

#print axioms form_bridge
#print axioms axes_align
#print axioms axes_form
#print axioms axes_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
