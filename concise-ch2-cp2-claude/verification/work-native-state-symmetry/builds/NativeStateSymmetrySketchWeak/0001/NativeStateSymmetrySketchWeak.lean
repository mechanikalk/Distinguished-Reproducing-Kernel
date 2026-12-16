import NativeStateSymmetrySketchCore

/-! Moving the pivot transports the entire pencil. A nonzero unit suffices, with no explicit neighbor required. -/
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


variable (d : WeakSketch Q e f o)
include d

theorem WeakSketch.image (m : Generation.Parallel Q M) (mo : M o o) (mx : M x y)
    (rx : Radial Q e x) : Radial Q e y :=
  (d.low _).mpr ((m.compare d.upright mo mx).mp (d.bottom rx))

theorem WeakSketch.pencil (ra : Radial Q e a) (na : ¬ Origin Q a) (x : X) :
    Radial Q a x ↔ Radial Q e x := by
  obtain ⟨M,m,mo,ma,test⟩ := d.move a ra na
  obtain ⟨b,mx⟩ := m.onto x
  constructor
  · rintro (eq|away)
    · exact eq ▸ ra
    · exact d.image m mo mx (.inr ((test b x mx).mpr away))
  · intro rx
    have rb : Radial Q e b := d.image (parallel_reverse m) mo mx rx
    rcases rb with eq|away
    · subst b
      exact .inl (d.identify ra ((m.compare d.unit ma mx).mp ident) (d.bottom rx)).symm
    · exact .inr ((test b x mx).mp away)

theorem WeakSketch.orbit : PencilOrbit Q e o := by
  intro x
  obtain ⟨a,ra,s⟩ := d.read x
  rcases d.split ra with rfl|na
  · exact .inl s
  obtain ⟨_,m,mo,ma,_⟩ := d.move a ra na
  exact .inr ⟨_,_,m,mo,ma,s⟩

theorem WeakSketch.spine : Spine Q e f o :=
  (show LocalSpine Q e f o from ⟨d.origin,fun z => d.pin z,d.unit,d.low,d.pencil,
    d.reverse,d.exchange,d.orbits,d.slide,d.orbit⟩).spine

omit d in
theorem weak_pivot (p : Spine Q e f o) : WeakPivotMoves Q e o := by
  intro a ra na
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  refine ⟨M,m,mo,ma,?_⟩
  intro x y mx
  constructor
  · intro miss
    have ry := p.parallel_axis m mo (.inr miss) mx
    rcases (p.pencil ra na y).mpr ry with eq|away
    · subst y
      have same := (m.compare p.unit ma mx).mpr ident
      have ex := p.axis_unique (.inl rfl) (.inr miss) same
      exact (p.unit fun t hit => miss ⟨t,hit,ex ▸ hit⟩).elim
    · exact away
  · intro miss
    have ry := (p.pencil ra na y).mp (.inr miss)
    have rx : Radial Q e x := p.parallel_axis (parallel_reverse m) mo ry mx
    rcases rx with eq|away
    · subst x
      have same := (m.compare p.unit ma mx).mp ident
      have ay := p.axis_unique ra ry same
      exact (na fun t hit => miss ⟨t,hit,ay ▸ hit⟩).elim
    · exact away

omit d in
theorem weak_sketch_iff : WeakSketch Q e f o ↔ Spine Q e f o :=
  ⟨WeakSketch.spine,fun p => ⟨p.origin,p.unit,p.reverse,fun r => p.axis r,detects_spine p,
    p.exchange,p.orbits,p.axis_slide (.inl rfl),p.read,weak_pivot p⟩⟩

#print axioms WeakSketch.image
#print axioms WeakSketch.pencil
#print axioms WeakSketch.orbit
#print axioms WeakSketch.spine
#print axioms weak_pivot
#print axioms weak_sketch_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
