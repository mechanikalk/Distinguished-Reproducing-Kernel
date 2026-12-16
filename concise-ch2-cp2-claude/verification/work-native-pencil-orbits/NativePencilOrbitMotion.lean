import NativePencilOrbitMotionCore
import NativePencilOrbitAxis

/-! Conjugate axial slides by incidence bridges, then move their base
by a parallel motion. All constructions use relational images. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Generation (Slide Slides)
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q D : X → X → Prop} {e f o k y : X}
variable (p : Spine Q e f o)
include p

theorem Spine.bridge_pin (d : Bridge Q Q D) : D o o := by
  obtain ⟨_,a⟩ := d.left o
  exact p.pin ((d.origin a).mp p.origin) ▸ a

theorem Spine.move (x : X) : ∃ M, Generation.Parallel Q M ∧ M x o := by
  obtain ⟨D,a,d,xa,ra⟩ := p.orbits.transitive x
  obtain ⟨M,m,oa⟩ := p.axis_slide ra
  have v := via_bridge d m.toParallel
  exact ⟨Reverse (Via D M),⟨v.onto,v.total,fun n l r => (v.compare n l r).symm⟩,
    o,a,p.bridge_pin d,oa,xa⟩

theorem Spine.shift (x y : X) : ∃ M, Generation.Parallel Q M ∧ M x y := by
  obtain ⟨_,m,xo⟩ := p.move x
  obtain ⟨_,n,yo⟩ := p.move y
  exact ⟨_,parallel_join m n,o,xo,yo⟩

theorem Spine.first_slide (h : Same Q e o y) : ∃ M, Slide Q e M ∧ M o y := by
  obtain ⟨D,d,ef,_⟩ := p.exchange
  obtain ⟨a,ya⟩ := d.left y
  have oo := p.bridge_pin d
  obtain ⟨M,m,oa⟩ := p.axis_slide ((p.low a).mpr (d.same ef oo ya h))
  exact ⟨Via D M,via_slide d ef m,o,a,oo,oa,ya⟩

theorem Spine.origin_slide (nk : ¬ Origin Q k) (h : Same Q k o y) :
    ∃ M, Slide Q k M ∧ M o y := by
  obtain ⟨D,a,d,ka,ra⟩ := p.orbits.transitive k
  have na : ¬ Origin Q a := fun hz => nk ((d.origin ka).mpr hz)
  have oo := p.bridge_pin d
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨M,m,ob⟩ := p.first_slide ((p.change ra na o b).mp (d.same ka oo yb h))
  have along : Slide Q a M := ⟨m.toParallel,fun g => (p.change ra na _ _).mpr (m.along g)⟩
  exact ⟨Via D M,via_slide d ka along,o,b,oo,ob,yb⟩

theorem Spine.slides : Generation.Slides Q := by
  intro k nk x y h
  obtain ⟨D,d,xo⟩ := p.move x
  obtain ⟨b,yb⟩ := d.total y
  obtain ⟨M,m,ob⟩ := p.origin_slide nk ((d.compare nk xo yb).mp h)
  exact ⟨Via D M,via_motion d nk m,o,b,xo,ob,yb⟩

#print axioms Spine.bridge_pin
#print axioms Spine.move
#print axioms Spine.shift
#print axioms Spine.first_slide
#print axioms Spine.origin_slide
#print axioms Spine.slides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
