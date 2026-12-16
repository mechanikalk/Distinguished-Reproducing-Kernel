import NativeStateSymmetryAcross

/-! A single slide and motions preserving common neighbors at one pivot suffice. Only incidences, comparison pencils and motions of the given points occur in the tests. -/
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

def CommonNeighbor (Q : X → X → Prop) (x y : X) := ∃ t, Q x t ∧ Q y t

def PivotMoves (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a →
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y, M x y → (CommonNeighbor Q e x ↔ CommonNeighbor Q a y)

structure Sketch (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  edge : ∃ x, Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  axis : DistinctAxis Q e
  detect : Detects Q e f
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  read : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x
  move : PivotMoves Q e o

variable (d : Sketch Q e f o)
include d

theorem Sketch.unit : ¬ Origin Q e := by
  obtain ⟨x,h⟩ := d.edge
  exact fun z => z x h

theorem Sketch.upright : ¬ Origin Q f := by
  obtain ⟨_,g,h,_⟩ := d.exchange
  exact fun z => d.unit ((g.origin h).mpr z)

theorem Sketch.symm (x y : X) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := d.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (d.reverse rx ((g.edge dx dy).mp hit))

theorem Sketch.pin (hx : Origin Q x) : x=o :=
  d.axis (zero_axis d.origin) fun t =>
    ⟨fun g => (hx _ g).elim,fun g => (d.origin _ g).elim⟩

theorem Sketch.bottom (ra : Radial Q e a) : Same Q f o a := by
  intro t rt
  refine ⟨fun g => (d.origin _ g).elim,fun g => ?_⟩
  obtain ⟨_,m,mo,ma,_⟩ := d.move a ra (fun z => z t g)
  obtain ⟨_,j,u⟩ := d.slide
  exact ((m.compare d.upright mo ma).mp (j.along u) t rt).mpr g

theorem Sketch.identify (ra : Radial Q e a) (s : Same Q e a x) (h : Same Q f o x) : x=a := by
  have rows (na : ¬ Origin Q a) : SameRow Q a x := by
    obtain ⟨_,m,mo,ma,_⟩ := d.move a ra na
    obtain ⟨_,j,u⟩ := d.slide
    exact detects_row d.detect d.symm d.origin d.unit d.upright
      (parallel_join j.toParallel (parallel_reverse m)) ⟨e,u,ma⟩ s (link (flip (d.bottom ra)) h)
  apply d.axis ra
  intro t
  constructor
  · intro hit
    have na : ¬ Origin Q a := by
      intro z
      apply d.detect x _ t hit
      rintro k (r|r) v
      · exact z k ((s k r).mpr v)
      · exact d.origin k ((h k r).mpr v)
    exact (rows na t).mpr hit
  · exact fun hit => (rows (fun z => z t hit) t).mp hit

theorem Sketch.low (x : X) : Radial Q e x ↔ Same Q f o x := by
  refine ⟨d.bottom,?_⟩
  intro h
  obtain ⟨_,r,s⟩ := d.read x
  exact (d.identify r s h).symm ▸ r

theorem Sketch.split (ra : Radial Q e a) : a=o ∨ ¬ Origin Q a := by
  obtain ⟨_,j,u⟩ := d.slide
  obtain ⟨y,v⟩ := j.total a
  have h := link (d.bottom ra) (j.along v)
  rcases (d.low y).mpr h with rfl|away
  · exact .inl (d.identify (zero_axis d.origin) ((j.compare d.unit u v).mpr ident) (d.bottom ra))
  · right
    intro z
    obtain rfl := d.pin z
    have eq := d.identify (.inl rfl) ((j.compare d.unit u v).mp ident) h
    exact d.unit fun t g => away ⟨_,g,eq.symm ▸ g⟩

#print axioms CommonNeighbor
#print axioms PivotMoves
#print axioms Sketch
#print axioms Sketch.unit
#print axioms Sketch.upright
#print axioms Sketch.symm
#print axioms Sketch.pin
#print axioms Sketch.bottom
#print axioms Sketch.identify
#print axioms Sketch.low
#print axioms Sketch.split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
