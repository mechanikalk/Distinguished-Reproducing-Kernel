import NativeStateSymmetryPhase

/-! Starting with one supported unit, classify the entire orbit of possible marks and all other realizations of the same incidence relation. -/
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

def Reaches (Q : X → X → Prop) (e a : X) := ∃ D, Bridge Q Q D ∧ D e a

def Normal (Q : X → X → Prop) (a : X) :=
  ∃ o b, Origin Q o ∧ IntrinsicSum Q b a o ∧ Q b a

theorem normal_image (d : Bridge Q P D) (m : D e g) (h : Normal Q e) : Normal P g := by
  obtain ⟨o,b,r,t,k⟩ := h
  obtain ⟨u,w⟩ := d.left o
  obtain ⟨v,bv⟩ := d.left b
  exact ⟨_,_,(d.origin w).mp r,push_sum d bv m w t,(d.edge bv m).mp k⟩

theorem axial_normal (p : Spine Q e f o) (ra : Radial Q e a) (t : Normal Q a) :
    Anchor Q a := by
  obtain ⟨z,b,h,s,j⟩ := t
  obtain rfl := p.pin h
  have n : ¬ Origin Q a := fun h => h _ (p.symmetric j)
  have r : Radial Q e b := p.parallel_axis (M:=fun x y => IntrinsicSum Q x y z)
    (negate_parallel p) (p.bridge_pin (D:=fun x y => IntrinsicSum Q x y z) (negate_bridge p)) ra (negate_reverse p s)
  exact ⟨_,_,h,(p.pencil ra n _).mpr r,s,j⟩

theorem compose_bridge (d : Bridge Q P D) (c : Bridge P U M) :
    Bridge Q U (fun x z => ∃ y, D x y ∧ M y z) := by
  constructor
  · intro x
    obtain ⟨y,t⟩ := d.left x
    obtain ⟨z,k⟩ := c.left y
    exact ⟨z,y,t,k⟩
  · intro z
    obtain ⟨y,t⟩ := c.right z
    obtain ⟨x,k⟩ := d.right y
    exact ⟨x,y,k,t⟩
  · rintro _ _ _ _ ⟨_,t,k⟩ ⟨_,l,b⟩
    exact (d.edge t l).trans (c.edge k b)

theorem orbit_iff (h : Pointed Q e) : Reaches Q e a ↔ Normal Q a := by
  obtain ⟨f,o,t⟩ := h
  obtain ⟨p,m,c⟩ := presentation_iff.mp t
  constructor
  · rintro ⟨D,d,g⟩
    obtain ⟨_,_,r,_,w,k⟩ := push_anchor d g m
    exact ⟨_,_,r,w,k⟩
  intro u
  obtain ⟨D,b,d,g,r⟩ := p.orbits.transitive a
  obtain ⟨M,z,_,_,v,_⟩ := phase p m ((central_iff p).mp c) r
    (axial_normal p r (normal_image d g u))
  exact ⟨_,compose_bridge z d.flip,b,v,g⟩

theorem anchor_orbit (h : Pointed Q e) : Anchor Q a ↔ Reaches Q e a := by
  constructor
  · rintro ⟨_,_,r,_,w,k⟩
    exact (orbit_iff h).mpr ⟨_,_,r,w,k⟩
  · rintro ⟨D,d,g⟩
    obtain ⟨_,_,t⟩ := h
    exact push_anchor d g t.realizes.anchor

theorem unit_classification (h : Pointed Q e) :
    Pointed Q a ↔ Normal Q a ∧ DistinctAxis Q a := by
  constructor
  · rintro ⟨_,_,k⟩
    exact ⟨(orbit_iff h).mp ((anchor_orbit h).mp k.realizes.anchor),
      fun r => k.realizes.spine.axis r⟩
  · rintro ⟨v,r⟩
    obtain ⟨_,d,m⟩ := (orbit_iff h).mpr v
    obtain ⟨_,_,k⟩ := id h
    exact (movable_iff h d m).mpr ⟨r,k.realizes.spine.thin⟩

theorem unit_orbit (h : Pointed Q e) (v : Pointed Q a) : Reaches Q e a :=
  (orbit_iff h).mpr ((unit_classification h).mp v).1

#print axioms Reaches
#print axioms Normal
#print axioms normal_image
#print axioms axial_normal
#print axioms compose_bridge
#print axioms orbit_iff
#print axioms anchor_orbit
#print axioms unit_classification
#print axioms unit_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
