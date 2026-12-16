import NativePolarTransportAlong
import NativePolarTransportUniform
import NativePolarTransportEdges
import NativePolarTransportOperationsPower

/-! A compact table and three marks. All reference tests read the table's own incidences. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Site (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  Marks Q e f o ∧ ¬ Origin Q e ∧ (∃ M, Slide Q f M ∧ M o e) ∧ AlongTable Q e f K

def Datum (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Site Q e f o K ∧ Tests Q e f K

def Partners (K L : X → X → X → Prop) (e f o : X) :=
  Datum K e f o ∧ Survey (KernelEdges K) e f L false

theorem Datum.spine (h : Datum K e f o) : Spine (KernelEdges K) e f o := by
  obtain ⟨m,n,s,⟨_,d,u,v,test⟩,reach⟩ := h.1
  refine m.spine ⟨_,d.bridge,u,v,fun k r => test _ _ k r⟩ ?_ n s
  intro x
  obtain ⟨_,_,act,rest⟩ := reach x
  exact ⟨_,_,act.bridge,rest⟩

theorem Datum.anchor (h : Datum K e f o) : Anchor (KernelEdges K) e :=
  h.2.anchor h.spine (fun _ t => t)

theorem datum_iff : Datum K e f o ↔
    let Q := KernelEdges K
    Spine Q e f o ∧ Anchor Q e ∧ Abelian Q e f ∧ Agree K (Dual Q e true) := by
  constructor
  · intro h
    exact ⟨h.spine,h.anchor,(tests_iff h.spine h.anchor).mp h.2⟩
  · rintro ⟨p,a,c,g⟩
    exact ⟨⟨p.marks,p.unit,p.local_spine.slide,along_direct p a c true g⟩,
      (tests_iff p a).mpr ⟨c,g⟩⟩

theorem datum_local : Datum K e f o ↔
    let Q := KernelEdges K
    LocalSpine Q e f o ∧ Tests Q e f K := by
  refine ⟨fun h => ⟨h.spine.local_spine,h.2⟩,?_⟩
  rintro ⟨l,k⟩
  have a := k.anchor l.spine (fun _ t => t)
  exact datum_iff.mpr ⟨l.spine,a,(tests_iff l.spine a).mp k⟩

theorem partners_iff : Partners K L e f o ↔
    let Q := KernelEdges K
    Spine Q e f o ∧ Anchor Q e ∧ Abelian Q e f ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  constructor
  · rintro ⟨h,s⟩
    obtain ⟨p,a,c,k⟩ := datum_iff.mp h
    exact ⟨p,a,c,k,(survey_iff_direct p a c false).mp s⟩
  · rintro ⟨p,a,c,k,g⟩
    exact ⟨datum_iff.mpr ⟨p,a,c,k⟩,(survey_iff_direct p a c false).mpr g⟩

theorem old_iff : CompactData K e f o ↔ Datum K e f o ∧ Contact (KernelEdges K) e f := by
  constructor
  · intro h
    obtain ⟨_,d,g⟩ := compact_iff.mp h
    exact ⟨datum_iff.mpr ⟨h.spine,d.anchor,abelian_of_planar d,g⟩,contact_of_planar d⟩
  · rintro ⟨h,s⟩
    obtain ⟨p,a,_,g⟩ := datum_iff.mp h
    exact compact_iff.mpr ⟨p.origin,p.contact_plane a s,g⟩

theorem Datum.partner (h : Datum K e f o) :
    Partners K (SignedRatio (KernelEdges K) e f false) e f o ∧
    ∀ L, Partners K L e f o → Agree L (SignedRatio (KernelEdges K) e f false) := by
  obtain ⟨p,a,c,k⟩ := datum_iff.mp h
  have g := (signed_equations p a c false).1
  exact ⟨partners_iff.mpr ⟨p,a,c,k,g⟩,fun _ h x y z =>
    ((partners_iff.mp h).2.2.2.2 x y z).trans (g x y z).symm⟩

#print axioms Site
#print axioms Datum
#print axioms Partners
#print axioms Datum.spine
#print axioms Datum.anchor
#print axioms datum_iff
#print axioms datum_local
#print axioms partners_iff
#print axioms old_iff
#print axioms Datum.partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
