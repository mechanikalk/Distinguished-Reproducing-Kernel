import NativeGraphDual

/-! Read coordinates against a pair of transported axes. Equal readings imply equal rows. Reconstruct both components by ordered left scaling. -/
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

def ReadAxes (Q : X → X → Prop) (e f u v x z : X) :=
  ∃ a b, Projective.pairing Q e x u a ∧ Projective.pairing Q e x v b ∧ Grid Q e f a b z

variable (p : Spine Q e f o)
include p

theorem axes_probe (nu : ¬ Origin Q u)
    (a : Projective.pairing Q e x u r) (b : Projective.pairing Q e y u r) :
    Same Q u x y := by
  intro t rt
  obtain ⟨_,l⟩ := radial_scale p nu rt
  exact (a.2 _ _ l).symm.trans (b.2 _ _ l)

theorem axes_total (u v x : X) : ∃ z, ReadAxes Q e f u v x z := by
  obtain ⟨_,ra,xu,_⟩ := pair_value p x u
  obtain ⟨_,rb,xv,_⟩ := pair_value p x v
  obtain ⟨_,g⟩ := p.incidence.make p.moves ra rb
  exact ⟨_,_,_,xu,xv,g⟩

variable (d : Bridge Q Q D) (du : D e u) (dv : D f v)
include d du dv

theorem axes_same (xu : Projective.pairing Q e x u a) (xv : Projective.pairing Q e x v b)
    (yu : Projective.pairing Q e y u a) (yv : Projective.pairing Q e y v b) : SameRow Q x y := by
  have su := axes_probe p (fun h => p.unit ((d.origin du).mpr h)) xu yu
  have sv := axes_probe p (fun h => p.upright ((d.origin dv).mpr h)) xv yv
  obtain ⟨_,a⟩ := d.right x
  obtain ⟨_,b⟩ := d.right y
  have same := p.separate (d.flip.same du a b su) (d.flip.same dv a b sv)
  intro z
  obtain ⟨_,k⟩ := d.right z
  exact (d.edge a k).symm.trans ((same _).trans (d.edge b k))

variable (anc : Anchor Q e)
include anc

theorem axes_norm : Projective.pairing Q e u u e ∧ Projective.pairing Q e v v e ∧
    Projective.pairing Q e u v o := by
  obtain ⟨_,m,ef,_,_⟩ := p.exchange
  exact ⟨image_norm p anc d du,image_norm p anc (bridge_chain m d) ⟨_,ef,dv⟩,
    silent_pair p (silent_bridge d du dv ((Reproduction.silent_iff p p.upright).mpr (right_axes p).1))⟩

theorem axes_sum (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ x y z, ProjectiveScale Q e a u x ∧ ProjectiveScale Q e b v y ∧
      IntrinsicSum Q x y z ∧ Projective.pairing Q e z u a ∧ Projective.pairing Q e z v b := by
  obtain ⟨uu,vv,uv⟩ := axes_norm p d du dv anc
  obtain ⟨x,l⟩ := scale_full p ra u
  obtain ⟨y,r⟩ := scale_full p rb v
  obtain ⟨z,s⟩ := sum_full p x y
  have m := Seed.moves p.incidence p.moves
  exact ⟨x,y,z,l,r,s,
    add_first p s (scale_pairing_left p l uu (p.unit_right ra))
      (scale_pairing_left p r (square_zero_flip p uv) (p.times_zero_right rb))
      (m.plus_zero ra p.origin),
    add_first p s (scale_pairing_left p l uv (p.times_zero_right ra))
      (scale_pairing_left p r vv (p.unit_right rb)) (m.commute p.origin (m.plus_zero rb p.origin))⟩

theorem axes_onto (z : X) : ∃ x, ReadAxes Q e f u v x z := by
  obtain ⟨_,_,g⟩ := p.cover z
  obtain ⟨_,_,x,_,_,_,a,b⟩ := axes_sum p d du dv anc g.1 g.2.1
  exact ⟨x,_,_,a,b,g⟩

#print axioms ReadAxes
#print axioms axes_probe
#print axioms axes_total
#print axioms axes_same
#print axioms axes_norm
#print axioms axes_sum
#print axioms axes_onto
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
