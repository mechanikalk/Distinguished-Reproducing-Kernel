import PositiveBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

variable {a' b' c' d' u' v' h' : X}

/-- The discrepancy B+C-2A is a norm, and its vanishing forces D=A.
    A,B,C,D are the four outputs, in the order oo,oe,om,ee. -/
def positive_balance (Q : X → X → Prop) (e f o a b c d : X) :=
  ∃ u v h, Plus Q e f a a u ∧ Plus Q e f b c v ∧ Plus Q e f u h v ∧
    SquareValue Q e f h ∧ (h=o → d=a)

theorem positive_cancel (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (add : Plus Q e f x y o) : x=o ∧ y=o := by
  have op := Seed.moves p.incidence p.moves
  have rx := (norm_square_fixed p sx).1
  rcases p.split rx with z|nz
  · have xo := p.pin z
    subst x
    exact ⟨rfl,op.cancel p.origin add (op.plus_zero rx p.origin)⟩
  exact (norm_sum_live p sx sy nz add p.origin).elim

theorem positive_add (p : Spine Q e f o) (anc : Anchor Q e)
    (A : positive_balance Q e f o a b c d) (B : positive_balance Q e f o a' b' c' d')
    (ax : Plus Q e f a a' x) (byy : Plus Q e f b b' y)
    (cz : Plus Q e f c c' z) (dt : Plus Q e f d d' t) :
    positive_balance Q e f o x y z t := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,v,h,aa,bc,uh,sh,zero⟩ := A
  obtain ⟨u',v',h',aa',bc',uh',sh',zero'⟩ := B
  obtain ⟨_,uu⟩ := op.sum_exists p.origin aa.1 aa'.1
  obtain ⟨_,vv⟩ := op.sum_exists p.origin bc.1 bc'.1
  obtain ⟨_,hh⟩ := op.sum_exists p.origin (norm_square_fixed p sh).1 (norm_square_fixed p sh').1
  refine ⟨_,_,_,p.plus_medial ax ax aa aa' uu,p.plus_medial byy cz bc bc' vv,
    p.plus_medial uu hh uh uh' vv,square_sum p anc sh sh' hh,?_⟩
  intro eq
  obtain ⟨l,g⟩ := positive_cancel p sh sh' (eq ▸ hh)
  exact op.single p.origin ((zero l) ▸ (zero' g) ▸ dt : Plus Q e f a a' t) ax

theorem positive_scale (p : Spine Q e f o) (comm : Abelian Q e f)
    (A : positive_balance Q e f o a b c d) (sw : SquareValue Q e f w)
    (ax : Times Q e f w a x) (byy : Times Q e f w b y)
    (cz : Times Q e f w c z) (dt : Times Q e f w d t) :
    positive_balance Q e f o x y z t := by
  obtain ⟨u,v,h,aa,bc,uh,sh,zero⟩ := A
  have rw := (product_axes ax).1
  obtain ⟨_,wu⟩ := p.product rw aa.1
  obtain ⟨_,wv⟩ := p.product rw bc.1
  obtain ⟨_,wh⟩ := p.product rw (norm_square_fixed p sh).1
  refine ⟨_,_,_,p.left_dist aa ax ax wu,p.left_dist bc byy cz wv,
    p.left_dist uh wu wh wv,square_product p (unit_central comm) sw sh wh,?_⟩
  intro eq
  rcases p.split rw with z|nz
  · have vanish {i j} (ij : Times Q e f w i j) : j=o :=
      p.incidence.rays.single ij ((p.pin z).symm ▸ p.times_zero_left (product_axes ij).2)
    exact (vanish dt).trans (vanish ax).symm
  have ho := p.cancel_right nz (comm (show Times Q e f w h o from eq ▸ wh))
    (p.times_zero_left rw)
  exact p.incidence.rays.single ((zero ho) ▸ dt : Times Q e f w a t) ax

#print axioms positive_balance
#print axioms positive_cancel
#print axioms positive_add
#print axioms positive_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
