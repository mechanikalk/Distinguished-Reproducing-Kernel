import NativeStateSymmetryOpposite
import NativeStateSymmetryMovement
import NativeStateSymmetryNegate

/-! Moving a normalized axial point to the unit is forced by commutativity and its contact with its additive opposite. -/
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

theorem axial_norm (p : Spine Q e f o) (h : Anchor Q e)
    (ra : Radial Q e a) (ha : Anchor Q a) (ak : Adjoint Q e f a k) :
    Times Q e f a k e := by
  obtain ⟨u,b,hu,rb,sum,hit⟩ := ha
  obtain rfl := p.pin hu
  have na : ¬ Origin Q a := fun t => t b (p.symmetric hit)
  have be := (p.pencil ra na _).mp rb
  have add := (p.incidence.projective_plus p.moves b a u).mp ⟨be,ra,zero_axis hu,sum⟩
  obtain ⟨v,bk⟩ := p.product be ak.1
  obtain ⟨w,aw⟩ := p.product ra ak.1
  have ev := (pair_hit p (line_pair p be ak bk)).mp hit
  obtain ⟨s,hs,opp⟩ := (anchor_edge p.incidence p.moves h (product_axis bk)).mp ev
  have z := right_dist p add bk aw (p.times_zero_left ak.1)
  have ops := Seed.moves p.incidence p.moves
  have we := ops.cancel hu z (ops.commute hu (p.pin hs ▸ opp))
  exact we ▸ aw

theorem phase (p : Spine Q e f o) (h : Anchor Q e) (c : Abelian Q e f)
    (ra : Radial Q e a) (ha : Anchor Q a) :
    ∃ M, Bridge Q Q M ∧ Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y u v, M x u → M y v → ∀ t,
        Projective.pairing Q e x y t ↔ Projective.pairing Q e u v t := by
  obtain ⟨k,ak⟩ := adjoint_exists p ra
  have norm := axial_norm p h ra ha ak
  have na : ¬ Origin Q a := by
    obtain ⟨_,_,_,_,_,t⟩ := ha
    exact fun r => r _ (p.symmetric t)
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  have go {x y u v t : X} (xu : M x u) (yv : M y v) (g : Projective.pairing Q e x y t) :
      Projective.pairing Q e u v t := by
    obtain ⟨r,prod⟩ := p.product ra g.1
    exact pair_move p m m mo mo ma ma ak xu yv g prod
      (p.associate (c prod) norm (p.unit_right g.1))
  refine ⟨M,⟨m.total,m.onto,?_⟩,m,mo,ma,?_⟩
  · intro x y u v xu yv
    obtain ⟨_,_,g,_⟩ := pair_value p x y
    exact (pair_hit p g).trans (pair_hit p (go xu yv g)).symm
  intro x y u v xu yv t
  refine ⟨go xu yv,?_⟩
  intro b
  obtain ⟨r,_,g,_⟩ := pair_value p x y
  exact pair_unique p (go xu yv g) b ▸ g

#print axioms axial_norm
#print axioms phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
