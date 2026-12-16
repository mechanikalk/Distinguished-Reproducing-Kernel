import NativeGraphDual

/-! Lift a single column of incidence motions by normalizing the first projection and transporting the missing transverse component. -/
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


theorem slice_silence (ho : Origin Q o) (d : Bridge Q Q D)
    (dk : D k t) (dx : D x y) (zero : Same Q k o x) : Same Q t o y := by
  obtain ⟨a,da⟩ := d.left o
  have ha := (d.origin da).mp ho
  exact link (fun w _ => ⟨fun h => (ho w h).elim,fun h => (ha w h).elim⟩)
    (d.same dk da dx zero)

theorem slice_reach (ho : Origin Q o) (sy : ∀ {x y}, Q x y → Q y x)
    (ne : ¬ Origin Q e) (hi : Same Q e o f) (r : Resolve Q e f o)
    (rx : Radial Q e x) : ImagePoint Q e o x := by
  have quiet : Quiet Q f o x := by
    intro t _ img h
    have z : Same Q e o t := by
      rcases img with rfl|⟨_,m,a,b⟩
      · exact ident
      exact (m.compare ne a b).mp hi
    exact ho x ((z x rx).mpr (sy h))
  obtain ⟨a,i,_,only⟩ := r x
  exact (only x quiet ident).symm ▸ i

theorem slice_normalize (ho : Origin Q o) (d : Bridge Q Q D) (de : D e f)
    (ne : ¬ Origin Q e) (r : Resolve Q e f o) (thin : Thin Q)
    (s : ∀ y, Same Q e e y → ∃ S b, Bridge Q Q S ∧ S y b ∧ Same Q f o b) :
    Rotation Q e o := by
  have nf : ¬ Origin Q f := fun z => ne ((d.origin de).mpr z)
  have finish {y : X} (h : Same Q f o y) : ImagePoint Q e o y := by
    obtain ⟨_,i,_,only⟩ := r y
    have q : Quiet Q f o y := fun t rt _ k => ho t ((h t rt).mpr k)
    exact (only y q ident).symm ▸ i
  intro x
  obtain ⟨a,i,read,_⟩ := r x
  rcases i with rfl|⟨_,m,mo,ma⟩
  · obtain ⟨_,dx⟩ := d.left x
    exact ⟨_,_,d,dx,finish (slice_silence ho d de dx read),
      fun _ t => thin (d.flip.same_row dx t)⟩
  obtain ⟨y,my⟩ := m.onto x
  obtain ⟨_,_,g,gy,low⟩ := s y ((m.compare ne ma my).mpr read)
  obtain ⟨k,gk⟩ := g.right f
  obtain ⟨_,gx⟩ := g.left x
  have nk : ¬ Origin Q k := fun z => nf ((g.origin gk).mp z)
  have y0 := slice_silence ho g.flip gk gy low
  have x0 := (m.compare nk mo my).mp y0
  exact ⟨_,_,g,gx,finish (slice_silence ho g gk gx x0),
    fun _ t => thin (g.flip.same_row gx t)⟩

theorem slice_rotation (ho : Origin Q o) (sy : ∀ {x y}, Q x y → Q y x)
    (ax : ExchangeAxes Q e f) (ne : ¬ Origin Q e) (lo : Same Q f o e)
    (r : Resolve Q e f o) (thin : Thin Q) (s : Sweep Q e) : Rotation Q e o := by
  obtain ⟨_,d,de,df,_⟩ := ax
  have nf : ¬ Origin Q f := fun z => ne ((d.origin de).mpr z)
  have hi := slice_silence ho d df de lo
  apply slice_normalize ho d de ne r thin
  intro x c
  obtain ⟨_,y,g,t,ry⟩ := s x c
  refine ⟨_,_,g,t,?_⟩
  rcases slice_reach ho (fun h => sy h) ne hi r ry with rfl|⟨_,m,mo,my⟩
  · exact ident
  exact (m.compare nf mo my).mp lo

#print axioms slice_silence
#print axioms slice_reach
#print axioms slice_normalize
#print axioms slice_rotation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
