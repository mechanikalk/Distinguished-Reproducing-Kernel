import NativePolarReturnLaw
import NativePolarReturnSlide
import NativePolarReturnPencil

/-! A restricted probe tests only actual images of the transverse point. Ask for a unique representative with no such hit. -/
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

def ImagePoint (Q : X → X → Prop) (e o x : X) :=
  x=o ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e x

def Quiet (Q : X → X → Prop) (f o x : X) :=
  ∀ t, Radial Q f t → ImagePoint Q f o t → ¬ Q x t

def Resolve (Q : X → X → Prop) (e f o : X) :=
  ∀ x, ∃ a, ImagePoint Q e o a ∧ Same Q e a x ∧
    ∀ b, Quiet Q f o b → Same Q e b x → b=a

def Rotation (Q : X → X → Prop) (e o : X) :=
  ∀ x, ∃ S y, Bridge Q Q S ∧ S x y ∧ ImagePoint Q e o y ∧ ∀ z, S z y → ¬ x≠z

structure MotionCore (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  reverse : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Rotation Q e o
  read : Resolve Q e f o

structure MotionSketch (Q : X → X → Prop) (e f o : X) : Prop extends MotionCore Q e f o where
  slide : ∃ M, Slide Q f M ∧ M o e
  unit : ¬ Origin Q e

theorem image_self (Q : X → X → Prop) (e o : X) :
    ImagePoint Q e o e := .inr ⟨Eq,unchanged Q,rfl,rfl⟩

theorem image_under (d : Bridge Q P D) (de : D e g) (do' : D o j) (dx : D x y)
    (ix : ImagePoint Q e o x) (pin : ∀ z, Origin P z → z=j) (ho : Origin Q o) :
    ImagePoint P g j y := by
  rcases ix with rfl|⟨_,m,mo,me⟩
  · exact .inl (pin y ((d.origin dx).mp ho))
  exact .inr ⟨_,transport_parallel d m,⟨_,_,do',mo,do'⟩,⟨_,_,de,me,dx⟩⟩

variable (d : MotionCore Q e f o)
include d

theorem MotionCore.symm (x y : X) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx,_⟩ := d.orbits x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (d.reverse rx ((g.edge dx dy).mp hit))

theorem MotionCore.active (live : ∃ x y, Q x y) : ¬ Origin Q e := by
  intro ne
  obtain ⟨x,y,hit⟩ := live
  obtain ⟨_,_,g,gx,ix,_⟩ := d.orbits x
  obtain ⟨z,gy⟩ := g.left y
  have v := (g.edge gx gy).mp hit
  rcases ix with rfl|⟨_,m,mo,mx⟩
  · exact d.origin _ v
  have nz : ¬ Origin Q z := fun h => h _ (d.symm _ _ v)
  have s : Same Q z o e :=
    fun t _ => ⟨fun h => (d.origin _ h).elim,fun h => (ne _ h).elim⟩
  exact d.origin z (((m.compare nz mo mx).mp s z (.inl rfl)).mpr v)

omit d in
theorem MotionSketch.upright (d : MotionSketch Q e f o) : ¬ Origin Q f := by
  obtain ⟨_,g,h,_⟩ := d.exchange
  exact fun z => d.unit ((g.origin h).mpr z)

#print axioms ImagePoint
#print axioms Quiet
#print axioms Resolve
#print axioms Rotation
#print axioms MotionCore
#print axioms MotionSketch
#print axioms image_self
#print axioms image_under
#print axioms MotionCore.symm
#print axioms MotionCore.active
#print axioms MotionSketch.upright
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
