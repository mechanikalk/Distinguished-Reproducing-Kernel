import NativePencilOrbitPlane

/-! A single slide and the action of the stabilizer of the origin
on the first pencil generate both families of motions. A nonsilent
axial reading has a unique axial representative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop} {e f o a z : X}

def PencilOrbit (Q : X → X → Prop) (e o : X) :=
  ∀ x, Same Q e o x ∨
    ∃ M z, Generation.Parallel Q M ∧ M o o ∧ M e z ∧ Same Q e z x

structure LocalSpine (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  pin : ∀ {x}, Origin Q x → x=o
  unit : ¬ Origin Q e
  low : ∀ x, Radial Q e x ↔ Same Q f o x
  pencil : ∀ {a}, Radial Q e a → ¬ Origin Q a → ∀ x, Radial Q a x ↔ Radial Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  orbit : PencilOrbit Q e o

namespace LocalSpine
variable (p : LocalSpine Q e f o)
include p

theorem upright : ¬ Origin Q f := by
  obtain ⟨_,d,ef,_⟩ := p.exchange
  exact fun zero => p.unit ((d.origin ef).mpr zero)

theorem image (m : Generation.Parallel Q M) (mo : M o o) (mz : M e z) : Radial Q e z :=
  (p.low z).mpr ((m.compare p.upright mo mz).mp ((p.low e).mp (.inl rfl)))

theorem read (x : X) : ∃ a, Radial Q e a ∧ Same Q e a x := by
  rcases p.orbit x with silent|⟨_,_,m,mo,mz,same⟩
  · exact ⟨o,PencilMoves.zero_axis p.origin,silent⟩
  · exact ⟨_,p.image m mo mz,same⟩

theorem live (ra : Radial Q e a) (na : ¬ Origin Q a) : ¬ Same Q e o a := by
  intro silent
  apply na
  intro x hit
  obtain ⟨b,rb,bx⟩ := p.read x
  have ba := (bx a ra).mpr (p.reverse ra hit)
  exact p.origin b ((silent b rb).mpr (p.reverse rb ba))

theorem unique (ra : Radial Q e a) (na : ¬ Origin Q a) (rz : Radial Q e z)
    (same : Same Q e z a) : z=a := by
  rcases (p.pencil ra na z).mpr rz with eq|apart
  · exact eq.symm
  · exact False.elim (p.live ra na (fun t rt =>
      ⟨fun h => (p.origin t h).elim,fun h => (apart ⟨t,h,(same t rt).mpr h⟩).elim⟩))

theorem scale : ParallelOrbit Q e := by
  intro a ra na
  obtain ⟨M,z,m,mo,mz,same⟩ := (p.orbit a).resolve_left (p.live ra na)
  exact ⟨M,o,m,p.origin,mo,p.unique ra na (p.image m mo mz) same ▸ mz⟩

theorem to_image (m : Generation.Parallel Q M) (mo : M o o) (mz : M e z) :
    ∃ N, Slide Q f N ∧ N o z := by
  obtain ⟨D,d,de⟩ := p.slide
  have inv : Generation.Parallel Q (Reverse M) :=
    ⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩
  exact ⟨Via (Reverse M) D,via_motion inv p.upright d,o,e,mo,de,mz⟩

theorem center : CenterSlides Q e f o := by
  intro x
  rcases p.orbit x with silent|⟨_,z,m,mo,mz,same⟩
  · have stay : Slide Q f Eq := by
      refine ⟨⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,?_⟩,?_⟩
      · rintro _ _ _ _ _ _ rfl rfl
        exact Iff.rfl
      · rintro _ _ rfl
        exact ident
    exact ⟨Eq,x,stay,rfl,silent⟩
  · obtain ⟨N,n,oz⟩ := p.to_image m mo mz
    obtain ⟨y,yx⟩ := n.onto x
    exact ⟨Reverse N,y,⟨⟨n.onto,n.total,fun h l r => (n.compare h l r).symm⟩,
      fun g => flip (n.along g)⟩,yx,(n.compare p.unit oz yx).mpr same⟩

theorem spine : Spine Q e f o :=
  ⟨p.origin,p.pin,p.unit,p.low,p.pencil,p.reverse,p.exchange,p.orbits,p.center,p.scale⟩
end LocalSpine

theorem Spine.pencil_orbit (p : Spine Q e f o) : PencilOrbit Q e o := by
  intro x
  obtain ⟨a,ra,same⟩ := p.read x
  rcases p.split ra with zero|nz
  · exact .inl (p.pin zero ▸ same)
  · obtain ⟨M,_,m,ho,mo,ma⟩ := p.scale a ra nz
    exact .inr ⟨M,a,m,p.pin ho ▸ mo,ma,same⟩

theorem Spine.local_spine (p : Spine Q e f o) : LocalSpine Q e f o :=
  ⟨p.origin,p.pin,p.unit,p.low,p.pencil,p.reverse,p.exchange,p.orbits,
    p.axis_slide (.inl rfl),p.pencil_orbit⟩

theorem local_iff : LocalSpine Q e f o ↔ Spine Q e f o :=
  ⟨LocalSpine.spine,Spine.local_spine⟩

#print axioms PencilOrbit
#print axioms LocalSpine
#print axioms LocalSpine.upright
#print axioms LocalSpine.image
#print axioms LocalSpine.read
#print axioms LocalSpine.live
#print axioms LocalSpine.unique
#print axioms LocalSpine.scale
#print axioms LocalSpine.to_image
#print axioms LocalSpine.center
#print axioms LocalSpine.spine
#print axioms Spine.pencil_orbit
#print axioms Spine.local_spine
#print axioms local_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
