import NativeTranslationReturn

/-! Rigidity for any direction. A compatible map preserving one nonzero pencil pointwise on its classes and returning the origin must preserve all rows. -/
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

theorem along_bridge (m : Bridge Q Q M) (mk : M k a) (h : AlongPencil Q k D) :
    AlongPencil Q a (Transported M D) := by
  refine ⟨⟨transport_total m h.total,?_⟩,?_⟩
  · rintro j _ _ _ _ nj s ⟨_,_,dx,rx,du⟩ ⟨_,_,dy,ry,dv⟩
    obtain ⟨_,w⟩ := m.right j
    exact m.same w du dv (h.keep (fun v => nj ((m.origin w).mp v)) (m.flip.same w dx dy s) rx ry)
  rintro _ _ ⟨_,_,dx,r,dy⟩
  exact m.same mk dx dy (h.stays r)

variable (p : Spine Q e f o)
include p

theorem fixes_transverse (h : AlongPencil Q f D) (v : D o o) (t : D x y) : SameRow Q x y := by
  have s := (motion_converse p).toMotionCore
  have a : Gap Q f o := ⟨e,p.unit,(p.low e).mp (.inl rfl)⟩
  exact fixes_every_row s a h.toRespectsPencils (along_fixed s a h v)
    (p.incidence.point_sum p.moves).toProbeSum (fun _ => (spine_image p _).mp) t

theorem fixes_axis (h : AlongPencil Q e D) (v : D o o) (t : D x y) : SameRow Q x y := by
  obtain ⟨_,m,ef,_⟩ := p.exchange
  have oo := p.bridge_pin m
  obtain ⟨_,mx⟩ := m.left x
  obtain ⟨_,my⟩ := m.left y
  have r := fixes_transverse p (along_bridge m ef h) ⟨o,o,oo,v,oo⟩ ⟨x,y,mx,t,my⟩
  intro z
  obtain ⟨_,mz⟩ := m.left z
  exact (m.edge mx mz).trans ((r _).trans (m.edge my mz).symm)

theorem fixes_along (nk : ¬ Origin Q k) (h : AlongPencil Q k D) (v : D o o) (t : D x y) :
    SameRow Q x y := by
  obtain ⟨_,a,m,mk,ra⟩ := p.orbits.transitive k
  have na : ¬ Origin Q a := fun u => nk ((m.origin mk).mpr u)
  have b := along_bridge m mk h
  have c : AlongPencil Q e (Transported _ D) :=
    ⟨b.toRespectsPencils,fun w => (p.change ra na _ _).mp (b.stays w)⟩
  have oo := p.bridge_pin m
  obtain ⟨_,mx⟩ := m.left x
  obtain ⟨_,my⟩ := m.left y
  have r := fixes_axis p c ⟨o,o,oo,v,oo⟩ ⟨x,y,mx,t,my⟩
  intro z
  obtain ⟨_,mz⟩ := m.left z
  exact (m.edge mx mz).trans ((r _).trans (m.edge my mz).symm)

#print axioms along_bridge
#print axioms fixes_transverse
#print axioms fixes_axis
#print axioms fixes_along
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
