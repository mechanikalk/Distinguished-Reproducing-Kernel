import NativeAreaCompute

/-! Measure two areas independently. One is the Gram determinant, the other the rectangle on the crossed readings. Each is compared with the same nonzero diagonal rectangle. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

def GramAreas (Q : X → X → Prop) (e f : X) (s : Bool) (x y q t : X) :=
  ∃ u v a b g j d c l,
    Projective.form Q e s x x u ∧ Projective.form Q e s y y v ∧
    Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧
    Grid Q e f u a g ∧ Grid Q e f b v j ∧
    AreaProduct Q e f u v d ∧ ¬ Origin Q d ∧
    AreaProduct Q e f a b c ∧ Area Q e f g j l ∧
    AreaProduct Q e f q d l ∧ AreaProduct Q e f t d c

def AreaQuadrance (Q : X → X → Prop) (e f : X) (s : Bool) (x y q : X) :=
  ∃ t, GramAreas Q e f s x y q t

def AreaSpread (Q : X → X → Prop) (e f : X) (s : Bool) (x y t : X) :=
  ∃ q, GramAreas Q e f s x y q t

theorem normalise (td : Times Q e f t d c) (qd : Times Q e f q d l) (nd : ¬ Origin Q d) :
    Difference Q e f d c l ↔ Plus Q e f t q e := by
  obtain ⟨no,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have one := m.one_times (wedge_axes td).2
  refine ⟨?_,fun sum => m.right_dist r s no sum td qd one⟩
  intro sub
  obtain ⟨_,add⟩ := m.sum_exists ho (wedge_axes td).1 (wedge_axes qd).1
  obtain ⟨_,mul⟩ := m.product_exists r s add.1 (wedge_axes td).2
  obtain rfl := m.single ho (m.right_dist r s no add td qd mul) sub
  exact m.right_cancel r s no nd mul one ▸ add

#print axioms GramAreas
#print axioms AreaQuadrance
#print axioms AreaSpread

#print axioms normalise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
