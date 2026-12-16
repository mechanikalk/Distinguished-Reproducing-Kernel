import NativeShearBase

/-! A nonzero point detects its multiplier. Adding a point to a scaled copy adds the unit to its multiplier. -/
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


theorem scale_full (p : Spine Q e f o) (ra : Radial Q e a) (x : X) :
    ∃ u, ProjectiveScale Q e a x u := by
  obtain ⟨_,d,t⟩ := p.moves.dilations a ra
  obtain ⟨u,w⟩ := d.total x
  exact ⟨u,ra,_,u,d,t,w,fun _ => Iff.rfl⟩

theorem sum_full (p : Spine Q e f o) (x y : X) : ∃ z, IntrinsicSum Q x y z := by
  obtain ⟨z,t⟩ := (p.incidence.point_sum p.moves).total x y
  exact ⟨z,(p.incidence.intrinsic_sum p.moves _ _ _).mp t⟩

theorem fixed_scale (p : Spine Q e f o) (nx : ¬ Origin Q x)
    (l : ProjectiveScale Q e a x u) (r : ProjectiveScale Q e b x u) : a=b := by
  obtain ⟨_,_,_,_,_,gx,ac,ad,gu⟩ := (p.incidence.projective_scale p.moves _ _ _).mp l
  obtain ⟨_,_,_,_,_,gx',bc,bd,gu'⟩ := (p.incidence.projective_scale p.moves _ _ _).mp r
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gx' (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gu' (fun _ => Iff.rfl)
  rcases p.split gx.1 with hc|nc
  · rcases p.split gx.2.1 with hd|nd
    · obtain rfl := p.pin hc
      obtain rfl := p.pin hd
      have same := p.labels gx (p.row_zero (zero_axis p.origin))
      exact (nx (fun z hz => p.origin z ((same z).mp hz))).elim
    · exact p.cancel_right nd ad bd
  · exact p.cancel_right nc ac bc

theorem add_scaled (p : Spine Q e f o) (g : ProjectiveScale Q e a x v)
    (s : IntrinsicSum Q x v u) (h : Projective.plus Q e e a b) :
    ProjectiveScale Q e b x u := by
  obtain ⟨_,_,_,_,_,gx,ac,ad,gv⟩ := (p.incidence.projective_scale p.moves _ _ _).mp g
  obtain ⟨_,probe,add⟩ := s
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨sc,sd⟩ := p.incidence.sum_coords p.moves probe gx gv gu add
  have plus := (p.incidence.projective_plus p.moves _ _ _).mp h
  obtain ⟨_,bc⟩ := p.product plus.1 gx.1
  obtain ⟨_,bd⟩ := p.product plus.1 gx.2.1
  obtain rfl := p.incidence.single p.moves (p.right_dist plus (p.unit_left gx.1) ac bc) sc
  obtain rfl := p.incidence.single p.moves (p.right_dist plus (p.unit_left gx.2.1) ad bd) sd
  exact (p.incidence.projective_scale p.moves _ _ _).mpr ⟨plus.1,_,_,_,_,gx,bc,bd,gu⟩

#print axioms scale_full
#print axioms sum_full
#print axioms fixed_scale
#print axioms add_scaled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
