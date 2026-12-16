import NativePencilOrbitStep
import NativePencilOrbitContact
import NativePencilOrbitCancel

/-! One incidence match for each nonzero axial point forces every entry of the transpose test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable (p : Spine Q e f o)
include p

theorem Spine.contact_mirror (a : Anchor Q e) (c : Contact Q e f) : MirrorAt Q e f := by
  obtain ⟨r,re,rf,test⟩ := c
  refine ⟨r,re,rf,?_⟩
  intro x w rx rw
  rcases p.split rx with hz|nx
  · have rz := p.pin ((r.origin x).mp hz)
    rw [rz]
    refine ⟨fun h => (hz _ (p.symmetric h)).elim,?_⟩
    rintro ⟨t,g,b⟩
    have z : Times Q e f w o o :=
      ⟨w,e,p.incidence.axis p.origin rw,p.incidence.axis p.origin (.inl rfl),rw⟩
    have eq := p.incidence.rays.single g z
    have h := (anchor_edge p.incidence p.moves a (zero_axis p.origin)).mpr (eq ▸ b)
    exact (p.origin _ (p.symmetric h)).elim
  obtain ⟨_,u,v,m,⟨_,ho,mo⟩,mu,mv,hit,hv⟩ := test x rx nx
  have fix := p.pin ho
  have rr : Radial Q e (r.send x) := re ▸ (r.radial e x).mp rx
  have nr : ¬ Origin Q (r.send x) := fun h => nx ((r.origin x).mpr h)
  have ru := p.parallel_axis m (fix ▸ mo) (.inl rfl) mu
  have rv := p.parallel_axis m (fix ▸ mo) rr mv
  have out := p.parallel_product m (fix ▸ mo) mu rr mv
  have opp := (anchor_edge p.incidence p.moves a rv).mp hv
  constructor
  · intro h
    have eq := p.incidence.concurrent (p.symmetric hit) (p.symmetric h)
      ((p.pencil ru (fun hz => hz _ hit) w).mpr rw)
    exact ⟨v,eq ▸ out,opp⟩
  · rintro ⟨t,g,_,ht,b⟩
    obtain ⟨_,hv',l⟩ := opp
    have eq := (Seed.moves p.incidence p.moves).cancel p.origin (p.pin ht ▸ b) (p.pin hv' ▸ l)
    exact p.cancel_right nr (eq ▸ g : Times Q e f w (r.send x) v) out ▸ hit

theorem Spine.contact_plane (a : Anchor Q e) (c : Contact Q e f) : Planar Q e f :=
  planar_iff.mpr ⟨p.incidence,p.moves,p.contact_mirror a c,p.orbits⟩

theorem Spine.all_probes (s : Step Q e f o) (c : Contact Q e f) : Transpose Q e f :=
  (p.contact_plane (p.step_iff.mp s) c).transpose

theorem Spine.compact_plane (edge : Equivalent Q (KernelEdges K))
    (row : ∀ x y, ∃ z, K x y z) (mirror : Reflects Q e f K true) (c : Contact Q e f) :
    Planar Q e f :=
  p.contact_plane (p.compact_anchor edge row mirror (fun h => p.double_zero h)) c

omit p in
theorem local_plane : Planar Q e f ↔
    ∃ o, LocalSpine Q e f o ∧ Step Q e f o ∧ Contact Q e f := by
  constructor
  · intro d
    obtain ⟨o,ho⟩ := d.frame.origin
    have w := spine_of_planar d ho
    exact ⟨o,w.local_spine,w.step_iff.mpr d.anchor,contact_of_planar d⟩
  · rintro ⟨_,w,s,c⟩
    exact w.spine.contact_plane (w.spine.step_iff.mp s) c

#print axioms Spine.contact_mirror
#print axioms Spine.contact_plane
#print axioms Spine.all_probes
#print axioms Spine.compact_plane
#print axioms local_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
