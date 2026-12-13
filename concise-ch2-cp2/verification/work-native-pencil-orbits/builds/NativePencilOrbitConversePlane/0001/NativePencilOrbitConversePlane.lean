import NativePencilOrbitBase

/-! The incidence spine of a marked plane. The same exchange works in both directions, and the center slide preserves the second reading. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w o a b : X}
variable {K : X → X → X → Prop}

theorem switch_data (p : ReciprocalPanel Q e f i) :
    Switch Q e f e f ∧ Switch Q e f f e ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → Switch Q e f x x := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  have ge := p.incidence.axis ho (.inl rfl)
  have gf := p.incidence.mark ho
  refine ⟨⟨_,_,ge,gf⟩,⟨_,_,gf,ge⟩,?_⟩
  intro k x ck rx
  obtain ⟨a,_,g⟩ := p.incidence.cover x
  have diag : Grid Q e f a a x := ⟨g.1,g.1,g.2.2.1,k,x,ck,rx,g.2.2.1,ident⟩
  exact ⟨_,_,diag,diag⟩

theorem exchange_of_panel (p : ReciprocalPanel Q e f i) : ExchangeAxes Q e f :=
  ⟨_,bridge_of_pair p (switch_action p),switch_data p⟩

theorem center_of_panel (p : ReciprocalPanel Q e f i) (ho : Origin Q o) :
    CenterSlides Q e f o := by
  intro x
  obtain ⟨_,_,gx⟩ := p.incidence.cover x
  obtain ⟨y,gy⟩ := p.moves.make _ _ (zero_axis ho) gx.2.1
  obtain ⟨M,slide,xy⟩ := slides_of_motion p.movements p.incidence f p.incidence.upright
    x y (p.incidence.height gx gy)
  exact ⟨M,y,slide,xy,gy.2.2.1⟩

theorem spine_of_panel (p : ReciprocalPanel Q e f i) (ho : Origin Q o)
    (orbit : Homogeneous Q e) : Spine Q e f o := by
  have h : ShiftFrame Q e f := ⟨Generation.frame p,p.movements.shifts⟩
  exact ⟨ho,fun hx => p.moves.zero_unique hx ho,p.incidence.unit,
    fun _ => ⟨h.low ho,h.first_line ho⟩,
    fun ra na _ => ⟨h.stays ra na,h.axis_chain ra⟩,
    h.reverse,exchange_of_panel p,orbit,center_of_panel p ho,parallel_orbit p⟩

theorem spine_of_planar (h : Planar Q e f) (ho : Origin Q o) : Spine Q e f o :=
  let m := (planar_iff.mp h).mobile ho
  spine_of_panel m.panel ho m.homogeneous

#print axioms switch_data
#print axioms exchange_of_panel
#print axioms center_of_panel
#print axioms spine_of_panel
#print axioms spine_of_planar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
