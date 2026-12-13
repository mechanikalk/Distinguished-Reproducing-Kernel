import NativePolarReturnMotion

/-! Pencil images recover all radial tests at the pivot. Transport across the axis exchange recovers the transverse tests without selecting a global inverse. -/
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


variable (p : Spine Q e f o)
include p

theorem spine_image (x : X) : ImagePoint Q e o x ↔ Radial Q e x := by
  constructor
  · rintro (rfl|⟨_,m,mo,mx⟩)
    · exact zero_axis p.origin
    · exact p.parallel_axis m mo (.inl rfl) mx
  intro rx
  rcases p.split rx with z|n
  · exact .inl (p.pin z)
  · exact .inr (p.normalize rx n)

theorem spine_transverse (rx : Radial Q f x) : ImagePoint Q f o x := by
  obtain ⟨_,d,ef,_⟩ := p.exchange
  obtain ⟨a,g,_,ra⟩ := d.flip.ray ef rx
  exact image_under d ef (p.bridge_pin d) g ((spine_image p a).mpr ra)
    (fun _ z => p.pin z) p.origin

theorem spine_quiet (x : X) : Quiet Q f o x ↔ Radial Q e x := by
  apply Iff.trans _ (p.low x).symm
  constructor
  · intro h t rt
    exact ⟨fun g => (p.origin t g).elim,fun g => (h t rt (spine_transverse p rt) g).elim⟩
  exact fun h t rt _ g => p.origin t ((h t rt).mpr g)

theorem spine_resolve : Resolve Q e f o := by
  intro x
  obtain ⟨a,ra,s⟩ := p.read x
  exact ⟨a,(spine_image p a).mpr ra,s,fun b h g =>
    p.axis_unique ((spine_quiet p b).mp h) ra (link g (flip s))⟩

theorem spine_rotation : Rotation Q e o := by
  intro x
  obtain ⟨S,y,d,s,r,b⟩ := p.orbits x
  exact ⟨S,y,d,s,(spine_image p y).mpr r,b⟩

omit p in
theorem motion_converse (h : Start Q e f o) : MotionSketch Q e f o := by
  have p := h.1.spine
  exact ⟨p.origin,fun r => p.reverse ((spine_image p _).mp r),p.exchange,
    spine_rotation p,spine_resolve p,(slide_return_iff p).mpr h⟩

#print axioms spine_image
#print axioms spine_transverse
#print axioms spine_quiet
#print axioms spine_resolve
#print axioms spine_rotation
#print axioms motion_converse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
